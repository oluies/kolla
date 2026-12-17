package kolla.elab

import java.nio.file.{Files, Path}
import java.util.concurrent.TimeUnit
import scala.jdk.CollectionConverters.*

/** What the pipeline needs from the machine it runs on. */
final case class Config(
    /** An elan toolchain spec, for example `leanprover/lean4:v4.35.0`. */
    toolchain: String,
    /** A `lean4export` binary built against exactly that toolchain. */
    exporter: Path,
    /** `difftest/lean/ListDecls.lean`. */
    listDecls: Path,
    /** Wall-clock budget for each of the three steps. */
    timeoutMillis: Long = 60000L
)

/** Why a source did not become an export. */
enum Failure:
  /** Lean did not accept the source; `messages` is what it printed. */
  case Rejected(messages: String)

  /** The source elaborated but declares nothing, so there is nothing to check.
    *
    * This is refused rather than exported: `lean4export` given no declaration
    * list exports the whole environment, which for any file is all of `Init`.
    */
  case Empty

  case TimedOut(step: String)

  /** A step failed for a reason that is not the source's fault. */
  case Broken(step: String, detail: String)

/** Lean source in, a pruned export out.
  *
  * Three processes: `lean` compiles the source to an olean, `ListDecls` reads
  * the names that olean declares, and `lean4export` writes those names and
  * what they depend on. The pruning is the second step — without it the export
  * is the whole environment (docs/semantics.md P5).
  *
  * Elaborating Lean runs the source's own code: `#eval`, macros and tactics
  * execute with this process's permissions. Nothing here sandboxes that. The
  * caller decides whose source gets this far, and `Server` is where that is
  * decided.
  */
object Elaborate:

  /** The module name the source is compiled under, which is also the file name
    * Lean's messages carry.
    */
  val module = "Snippet"

  def apply(cfg: Config, source: String): Either[Failure, Array[Byte]] =
    val dir = Files.createTempDirectory("kolla-elab")
    try run(cfg, dir, source)
    finally removeRecursively(dir)

  private def run(cfg: Config, dir: Path, source: String): Either[Failure, Array[Byte]] =
    Files.write(dir.resolve(s"$module.lean"), source.getBytes("UTF-8"))
    val leanPath = Map("LEAN_PATH" -> dir.toString)
    for
      _ <- step(cfg, dir, "lean", Map.empty, Seq("lean", "-o", s"$module.olean", s"$module.lean")).flatMap { r =>
             // Lean reports errors on stdout and exits 1; anything it wrote is
             // what the author of the source needs to see.
             if r.exit == 0 then Right(())
             else Left(Failure.Rejected((r.outText + r.err).trim))
           }
      names <- step(cfg, dir, "ListDecls", leanPath, Seq("lean", "--run", cfg.listDecls.toString, module))
                 .flatMap(_.orBroken("ListDecls"))
                 .map(_.outText.linesIterator.map(_.trim).filter(_.nonEmpty).toList.sorted)
      _     <- if names.isEmpty then Left(Failure.Empty) else Right(())
      out   <- step(cfg, dir, "lean4export", leanPath, exportCommand(cfg, names))
                 .flatMap(_.orBroken("lean4export"))
    yield out.out

  /** `lean4export Snippet -- a b c`: the module to load, then the declarations
    * to export with their dependencies.
    */
  def exportCommand(cfg: Config, names: List[String]): Seq[String] =
    Seq(cfg.exporter.toString, module, "--") ++ names

  private final case class Ran(exit: Int, out: Array[Byte], err: String):
    def outText: String = new String(out, "UTF-8")
    def orBroken(what: String): Either[Failure, Ran] =
      if exit == 0 then Right(this)
      else Left(Failure.Broken(what, s"exit code $exit\n${(outText.takeRight(2000) + err.takeRight(2000)).trim}"))

  /** Runs one command under the toolchain, in `dir`, within the time budget.
    *
    * Output goes to files rather than pipes, so a child that writes more than
    * a pipe holds cannot block waiting for a reader.
    */
  private def step(
      cfg: Config,
      dir: Path,
      name: String,
      env: Map[String, String],
      cmd: Seq[String]
  ): Either[Failure, Ran] =
    val out = dir.resolve(s"$name.out")
    val err = dir.resolve(s"$name.err")
    val pb  = new ProcessBuilder((Seq("elan", "run", cfg.toolchain) ++ cmd).asJava)
    pb.directory(dir.toFile)
    env.foreach((k, v) => pb.environment().put(k, v))
    pb.redirectOutput(out.toFile)
    pb.redirectError(err.toFile)
    val proc =
      try pb.start()
      catch case e: java.io.IOException => return Left(Failure.Broken(name, e.getMessage))
    proc.getOutputStream.close()
    if proc.waitFor(cfg.timeoutMillis, TimeUnit.MILLISECONDS) then
      Right(Ran(proc.exitValue(), Files.readAllBytes(out), new String(Files.readAllBytes(err), "UTF-8")))
    else
      // `elan run` is a wrapper, so the process to stop may be its child.
      proc.descendants().forEach(p => { p.destroyForcibly(); () })
      proc.destroyForcibly()
      proc.waitFor()
      Left(Failure.TimedOut(name))

  private def removeRecursively(dir: Path): Unit =
    val walk = Files.walk(dir)
    try walk.sorted(java.util.Comparator.reverseOrder()).forEach(p => { Files.deleteIfExists(p); () })
    finally walk.close()
