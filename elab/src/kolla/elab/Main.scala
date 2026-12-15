package kolla.elab

import kolla.kernel.KernelProfile
import java.nio.file.{Files, Path, Paths}

/** The page, with a server behind it that elaborates.
  *
  * The page alone checks an export somebody already made. This adds the step
  * before that, which needs Lean itself and so cannot run in the browser:
  * source goes to this process, an export comes back, and the page checks it.
  */
object Main:

  final case class Options(
      host: String = "127.0.0.1",
      port: Int = 8080,
      toolchain: String = s"leanprover/lean4:${KernelProfile.default.release}",
      exporter: Option[Path] = None,
      listDecls: Path = Paths.get("difftest/lean/ListDecls.lean"),
      bundle: Path = Paths.get("out/web/js/bundle.dest"),
      timeoutMillis: Long = 60000L
  ):
    /** Where `difftest` builds the exporter for this toolchain. */
    def exporterPath: Path =
      exporter.getOrElse(
        Paths.get(".difftest", toolchain.replace('/', '-').replace(':', '-'), "lean4export/.lake/build/bin/lean4export")
      )

  val usage: String =
    """kolla-elab [options]
      |
      |  --port <n>         port to listen on (default 8080)
      |  --host <addr>      address to bind (default 127.0.0.1)
      |  --toolchain <spec> elan toolchain to elaborate with
      |  --exporter <path>  lean4export built against that toolchain
      |                     (default: the one difftest provisions under .difftest/)
      |  --list-decls <p>   ListDecls.lean (default difftest/lean/ListDecls.lean)
      |  --bundle <dir>     the web bundle (default out/web/js/bundle.dest)
      |  --timeout <ms>     budget for each Lean step (default 60000)
      |
      |Elaborating Lean runs the submitted source as code on this machine. Keep the
      |default bind address unless everyone who can reach the port is trusted with
      |a shell here.""".stripMargin

  def parse(args: List[String], acc: Options = Options()): Either[String, Options] =
    args match
      case Nil                           => Right(acc)
      case "--port" :: v :: rest         => v.toIntOption.toRight(s"--port: not a number: $v").flatMap(p => parse(rest, acc.copy(port = p)))
      case "--host" :: v :: rest         => parse(rest, acc.copy(host = v))
      case "--toolchain" :: v :: rest    => parse(rest, acc.copy(toolchain = v))
      case "--exporter" :: v :: rest     => parse(rest, acc.copy(exporter = Some(Paths.get(v))))
      case "--list-decls" :: v :: rest   => parse(rest, acc.copy(listDecls = Paths.get(v)))
      case "--bundle" :: v :: rest       => parse(rest, acc.copy(bundle = Paths.get(v)))
      case "--timeout" :: v :: rest      => v.toLongOption.toRight(s"--timeout: not a number: $v").flatMap(t => parse(rest, acc.copy(timeoutMillis = t)))
      case other :: _                    => Left(s"unknown or incomplete option: $other")

  /** What has to exist before the first request, so a missing piece is named
    * at start-up rather than as a failed request.
    */
  def missing(o: Options): List[String] =
    List(
      Option.unless(Files.isExecutable(o.exporterPath))(
        s"no lean4export at ${o.exporterPath}; build one for ${o.toolchain} (mill difftest.run provisions it) or pass --exporter"
      ),
      Option.unless(Files.isRegularFile(o.listDecls))(s"no ListDecls script at ${o.listDecls}"),
      Option.unless(Files.isRegularFile(o.bundle.resolve("index.html")))(
        s"no web bundle at ${o.bundle}; run mill web.js.bundle"
      )
    ).flatten

  /** The nearest directory at or above the working directory that holds
    * `build.mill`, or the working directory if there is none.
    */
  def repoRoot: Path =
    val cwd = Paths.get("").toAbsolutePath.normalize
    Iterator.iterate(cwd)(_.getParent).takeWhile(_ != null).find(d => Files.exists(d.resolve("build.mill"))).getOrElse(cwd)

  def main(args: Array[String]): Unit =
    parse(args.toList) match
      case Left(message) =>
        System.err.println(message)
        System.err.println(usage)
        sys.exit(2)
      case Right(o) =>
        // mill starts a module in a directory of its own under out/, so
        // relative paths are taken from the repository root instead.
        val base = repoRoot
        val opts = o.copy(
          exporter = Some(base.resolve(o.exporterPath)),
          listDecls = base.resolve(o.listDecls),
          bundle = base.resolve(o.bundle)
        )
        val problems = missing(opts)
        if problems.nonEmpty then
          problems.foreach(System.err.println)
          sys.exit(2)
        val cfg     = Config(opts.toolchain, opts.exporterPath.toAbsolutePath, opts.listDecls.toAbsolutePath, opts.timeoutMillis)
        val profile = KernelProfile.forToolchain(opts.toolchain).label
        val server  = new Server(opts.host, opts.port, opts.bundle, opts.toolchain, profile, Elaborate(cfg, _))
        server.start()
        println(s"kolla: http://${opts.host}:${server.port}/  elaborating with ${opts.toolchain}, checking as $profile")
        if opts.host != "127.0.0.1" && opts.host != "localhost" then
          println(s"kolla: bound to ${opts.host}: anyone who can reach this port can run code on this machine")
        // The server's own threads keep the process alive from here.
