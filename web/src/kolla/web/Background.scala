package kolla.web

import kolla.kernel.KernelProfile
import kolla.leanexport.{Replay, ReplayTally}
import scala.scalajs.js

/** A check run off the page's own thread.
  *
  * The page and its worker are the same bundle: the page starts `main.js` as a
  * worker, and `Main` sees it has no document and calls `serve`. A worker has
  * no display to keep up with, so the check is one loop that reports now and
  * then, rather than slices fitted between frames — which also means it does
  * not depend on the page being given frames, or timers, to continue.
  */
object Background:

  /** How often a running check reports, in milliseconds. */
  val reportMillis: Double = 50

  /** The script a page starts as its worker: the bundle it was loaded from. */
  val script = "main.js"

  // ---- in the worker ----

  def isWorker: Boolean = js.typeOf(js.Dynamic.global.WorkerGlobalScope) != "undefined"

  /** Answers each request with a stream of `Shown`, the last one `done`. */
  def serve(): Unit =
    val self = js.Dynamic.global.self
    self.onmessage = (e: js.Dynamic) =>
      run(
        e.data.text.asInstanceOf[String],
        Main.profileOf(e.data.profile.asInstanceOf[String]),
        s => { self.postMessage(Shown.toJs(s)); () }
      )

  /** The whole check, reporting through `emit`. Exactly one report is `done`,
    * and it is the last.
    */
  def run(text: String, profile: KernelProfile, emit: Shown => Unit, now: () => Double = () => js.Date.now()): Unit =
    Main.parse(text) match
      case Left(message) => emit(Shown.failed(message))
      case Right(items) =>
        try
          val replay   = new Replay(items, profile)
          val t0       = now()
          var tally    = ReplayTally()
          var reported = t0
          def progress(done: Boolean) = Progress(tally, replay.position, replay.size, (now() - t0).toLong, done)
          while replay.hasNext do
            tally = tally.add(replay.next())
            if replay.hasNext && now() - reported >= reportMillis then
              reported = now()
              emit(Shown.of(progress(done = false)))
          emit(Shown.of(progress(done = true), Some(Rests.of(replay.environment))))
        catch
          // A rejection is an outcome and is in the tally; this is the check
          // itself failing, which the page should say rather than wait on.
          case e: Throwable => emit(Shown.failed(s"the check stopped: $e"))

  // ---- on the page ----

  private var worker: js.Dynamic = null
  private var unusable           = false

  /** Runs a check in the worker, or calls `unavailable` if there is none.
    *
    * A page opened from a file, or a host that forbids workers, cannot start
    * one; that is found out either here or from the worker's first error, and
    * from then on the page checks on its own thread as it used to.
    */
  def start(text: String, profile: String)(shown: Shown => Unit, unavailable: () => Unit): Unit =
    if unusable || js.typeOf(js.Dynamic.global.Worker) == "undefined" then unavailable()
    else
      try
        if worker == null then worker = js.Dynamic.newInstance(js.Dynamic.global.Worker)(script)
        var heard = false
        worker.onmessage = (e: js.Dynamic) =>
          heard = true
          shown(Shown.fromJs(e.data))
        worker.onerror = (e: js.Dynamic) =>
          e.preventDefault()
          worker = null
          if heard then shown(Shown.failed("the check stopped unexpectedly"))
          else
            unusable = true
            unavailable()
        worker.postMessage(js.Dynamic.literal(text = text, profile = profile))
        ()
      catch
        case _: Throwable =>
          unusable = true
          worker = null
          unavailable()
