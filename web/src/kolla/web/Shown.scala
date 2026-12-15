package kolla.web

import scala.scalajs.js

/** Everything the page displays about a run, as the strings it displays.
  *
  * A check runs in a worker, and what crosses from a worker to its page is
  * copied, not shared. Sending the finished strings keeps the page to writing
  * them into elements, and keeps one description of a run — `Progress` and
  * `Rests` — whichever side computed it.
  */
final case class Shown(
    status: String,
    counts: String = "",
    timing: String = "",
    rejection: String = "",
    verdictClass: String,
    percent: Int = 0,
    /** Whether this is the last word on the run. */
    done: Boolean,
    axioms: String = "",
    axiomsWarn: Boolean = false
)

object Shown:

  /** A run in progress or finished; `rests` once there is a whole environment
    * to describe.
    */
  def of(p: Progress, rests: Option[Rests] = None): Shown =
    Shown(
      status = p.status,
      counts = p.counts,
      timing = p.timing,
      rejection = p.firstRejection.getOrElse(""),
      verdictClass = p.verdictClass,
      percent = p.percent,
      done = p.done,
      axioms = rests.fold("")(_.note),
      axiomsWarn = rests.exists(_.warns)
    )

  /** A run that could not start or could not continue. */
  def failed(message: String): Shown = Shown(status = message, verdictClass = "error", done = true)

  def toJs(s: Shown): js.Dynamic =
    js.Dynamic.literal(
      status = s.status,
      counts = s.counts,
      timing = s.timing,
      rejection = s.rejection,
      verdictClass = s.verdictClass,
      percent = s.percent,
      done = s.done,
      axioms = s.axioms,
      axiomsWarn = s.axiomsWarn
    )

  def fromJs(d: js.Dynamic): Shown =
    Shown(
      status = d.status.asInstanceOf[String],
      counts = d.counts.asInstanceOf[String],
      timing = d.timing.asInstanceOf[String],
      rejection = d.rejection.asInstanceOf[String],
      verdictClass = d.verdictClass.asInstanceOf[String],
      percent = d.percent.asInstanceOf[Int],
      done = d.done.asInstanceOf[Boolean],
      axioms = d.axioms.asInstanceOf[String],
      axiomsWarn = d.axiomsWarn.asInstanceOf[Boolean]
    )
