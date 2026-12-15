package kolla.web

import kolla.kernel.KernelProfile
import kolla.leanexport.*
import scala.scalajs.js

/** kolla in the browser.
  *
  * A check runs in a worker (`Background`), so the page stays responsive and
  * the check does not depend on the page being visible. A page that cannot
  * start a worker checks on its own thread instead, in slices on the event
  * loop. There the slice size is a time budget, not a declaration count,
  * because declarations differ in cost by orders of magnitude — one `String`
  * theorem can outweigh a thousand constructors.
  */
object Main:

  /** Milliseconds of checking per animation frame. */
  val sliceMillis: Long = 24L

  def main(args: Array[String]): Unit =
    // The same bundle runs in a browser and under Node, where there is no
    // document. Node is how the differential platform gets a JS run to compare
    // per declaration; the page is the part that needs a DOM.
    if hasDocument then
      document.title = "kolla"
      Dom.append(document.body, Layout.page())
      Dom.on(Dom.byId("check"), "click")(start())
      Dom.on(Dom.byId("clear"), "click")(reset())
      Dom.on(Dom.byId("elaborate"), "click")(elaborate())
      // A frame asked for just before the page was hidden will not come, so
      // the check is picked up here instead of waiting to be looked at.
      Dom.on(js.Dynamic.global.document, "visibilitychange")(if document.hidden then Dom.post(() => resume()))
      Elab.server().foreach(offerElaboration)
    else if Background.isWorker then Background.serve()
    // The browser smoke test drives the page through this too, so it does not
    // have to synthesise events or know the element ids.
    // Assigned through `globalThis` rather than as a bare name: the bundle runs
    // in strict mode, where `kolla = ...` is a ReferenceError under Node's
    // module scope even though a browser would make it a global.
    js.Dynamic.global.globalThis.updateDynamic("kolla")(js.Dynamic.literal(
      check = (text: String, profile: String) => runToCompletion(text, profile),
      checkJson = (text: String, profile: String, source: String, platform: String) =>
        jsonLines(text, profile, source, platform),
      profiles = js.Array(KernelProfile.all.map(_.label)*)
    ))

  /** Whether there is a page to draw on.
    *
    * `js.isUndefined(global.document)` is not enough: the reference compiles to
    * a bare `document`, which under Node throws a ReferenceError rather than
    * yielding undefined. `js.typeOf` on a global-scope selection compiles to
    * `typeof document`, which is the one way to ask without evaluating.
    */
  private def hasDocument: Boolean =
    js.typeOf(js.Dynamic.global.document) != "undefined"

  /** The same lines the command line writes with `--json`.
    *
    * `difftest` parses these back into verdicts, so a JS run and a JVM run are
    * compared declaration by declaration rather than by a count.
    */
  private def jsonLines(text: String, profile: String, source: String, platform: String): js.Dynamic =
    parse(text) match
      case Left(message) => js.Dynamic.literal(error = message)
      case Right(items) =>
        // The caller names the platform: the same bundle is the `js` run under
        // Node and the `browser` run under Playwright, and a report that called
        // both `js` would be comparing a platform against itself.
        val label = if platform.isEmpty then "js" else platform
        val out   = ReplayJson.lines(items, profileOf(profile), source, label, () => js.Date.now())
        js.Dynamic.literal(lines = js.Array(out*))

  private var running = false

  /** Shows the source box, and checks as the release the server elaborates
    * with: an export is accepted under its own profile and generally not under
    * the others.
    */
  private def offerElaboration(info: Elab.Info): Unit =
    Dom.setText(
      "server",
      s"This page is served by an elaboration server running ${info.toolchain}. Lean source entered here " +
        "is sent to it; the export it returns appears below and is checked in this page."
    )
    Dom.byId("profile").value = info.profile
    Dom.byId("elab").hidden = false

  private def elaborate(): Unit =
    if running then () else
      running = true
      show(Shown(status = "elaborating", verdictClass = "running", done = false))
      // An export left from an earlier run would otherwise sit under a source
      // it does not belong to.
      Dom.byId("source").value = ""
      Elab.elaborate(Dom.value("lean"))(
        exported = text =>
          // Into the box, so what is checked is visibly the export and the
          // check is the same one a pasted export gets.
          Dom.byId("source").value = text
          running = false
          start()
        ,
        failed = (status, detail) =>
          running = false
          show(Shown.failed(status).copy(rejection = detail))
      )

  private def reset(): Unit =
    Dom.byId("source").value = ""
    Dom.byId("lean").value = ""
    show(Shown(status = "ready", verdictClass = "idle", done = true))

  private[web] def profileOf(label: String): KernelProfile =
    KernelProfile.all.find(_.label == label).getOrElse(KernelProfile.default)

  /** Checks what is in the box: in a worker where there is one, so the page
    * stays free and the check does not wait on the page being looked at.
    */
  private def start(): Unit =
    if running then () else
      val text = Dom.value("source")
      if text.trim.isEmpty then show(Shown.failed("paste an export file first"))
      else
        running = true
        show(Shown(status = "reading the export", verdictClass = "running", done = false))
        Background.start(text, Dom.value("profile"))(
          shown = s =>
            show(s)
            if s.done then running = false
          ,
          unavailable = () => startHere(text)
        )

  /** The same check on the page's own thread, for a page that cannot have a
    * worker.
    */
  private def startHere(text: String): Unit =
    parse(text) match
      case Left(message) =>
        running = false
        show(Shown.failed(message))
      case Right(items) =>
        val replay = new Replay(items, profileOf(Dom.value("profile")))
        slice(replay, ReplayTally(), js.Date.now())

  private[web] def parse(text: String): Either[String, Vector[ExportItem]] =
    if text.trim.isEmpty then Left("paste an export file first")
    else
      try Right(ExportReader.fromString(text).items)
      catch case e: Throwable => Left(s"could not read the export: ${e.getMessage}")

  /** The rest of a running check, between slices. */
  private var pending: Option[() => Unit] = None

  /** Runs what is pending, once: a frame and a message may both be on their
    * way to it, and whichever arrives second finds nothing.
    */
  private def resume(): Unit =
    val k = pending
    pending = None
    k.foreach(_())

  /** Continues after yielding to the browser.
    *
    * On a visible page that is the next animation frame, which paces the work
    * to the display. A hidden page gets no frames at all, so there the check
    * continues from a message task; nothing is being drawn, and a check that
    * stops when the reader looks away is one they come back to unfinished.
    */
  private def later(k: () => Unit): Unit =
    pending = Some(k)
    if document.hidden then Dom.post(() => resume())
    else
      window.requestAnimationFrame((_: Double) => resume())
      ()

  /** One frame's worth of checking, then yield to the browser. */
  private def slice(replay: Replay, tally0: ReplayTally, startedAt: Double): Unit =
    var tally = tally0
    val until = js.Date.now() + sliceMillis.toDouble
    while replay.hasNext && js.Date.now() < until do tally = tally.add(replay.next())
    val elapsed = (js.Date.now() - startedAt).toLong
    val done    = !replay.hasNext
    val progress = Progress(tally, replay.position, replay.size, elapsed, done)
    if done then
      running = false
      show(Shown.of(progress, Some(Rests.of(replay.environment))))
    else
      show(Shown.of(progress))
      val next = tally
      later(() => slice(replay, next, startedAt))

  /** The whole check at once, for the smoke test; returns the counts. */
  private def runToCompletion(text: String, profile: String): js.Dynamic =
    parse(text) match
      case Left(message) => js.Dynamic.literal(error = message)
      case Right(items) =>
        val replay = new Replay(items, profileOf(profile))
        val t0     = js.Date.now()
        var tally  = ReplayTally()
        while replay.hasNext do tally = tally.add(replay.next())
        val p = Progress(tally, replay.position, replay.size, (js.Date.now() - t0).toLong, done = true)
        show(Shown.of(p, Some(Rests.of(replay.environment))))
        js.Dynamic.literal(
          accepted = tally.accepted,
          rejected = tally.rejected,
          carriedOver = tally.carriedOver,
          errored = tally.failed,
          total = tally.total,
          ok = tally.ok,
          verdictClass = p.verdictClass
        )

  private def show(s: Shown): Unit =
    if hasDocument then
      Dom.setText("status", s.status)
      Dom.setText("counts", s.counts)
      Dom.setText("timing", s.timing)
      Dom.setText("rejection", s.rejection)
      Dom.setText("axioms", s.axioms)
      Dom.setHtmlClass("axioms", if s.axiomsWarn then "warn" else "")
      Dom.setHtmlClass("verdict", s.verdictClass)
      val bar = Dom.byId("bar")
      if bar != null then bar.style.width = s"${s.percent}%"
