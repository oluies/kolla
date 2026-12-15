package kolla.web

import kolla.kernel.{KernelProfile, Name}
import kolla.leanexport.{ReplayOutcome, ReplayStep, ReplayTally}
import scala.collection.mutable

class BackgroundSuite extends munit.FunSuite:

  private def reports(text: String): List[Shown] =
    val out = mutable.ListBuffer.empty[Shown]
    Background.run(text, KernelProfile.default, out += _)
    out.toList

  test("an empty box is one final report, and it is an error") {
    assertEquals(reports("  \n"), List(Shown.failed("paste an export file first")))
  }

  test("text that is not an export is one final report naming the reader's complaint") {
    val got = reports("this is not an export")
    assertEquals(got.length, 1)
    assert(got.head.done)
    assertEquals(got.head.verdictClass, "error")
    assert(clue(got.head.status).startsWith("could not read the export"))
  }

  test("a report survives the trip from the worker to the page") {
    val tally = ReplayTally().add(ReplayStep(List(Name.parse("t")), ReplayOutcome.Checked))
    val rests = Rests(Vector(Name.parse("sorryAx")), Vector(Name.parse("t")))
    val shown = Shown.of(Progress(tally, 1, 1, 7L, done = true), Some(rests))
    assertEquals(Shown.fromJs(Shown.toJs(shown)), shown)
    assert(shown.axiomsWarn)
    assertEquals(shown.verdictClass, "accepted")
  }

  test("a report mid-run says nothing about axioms yet") {
    val shown = Shown.of(Progress(ReplayTally(), 3, 10, 5L, done = false))
    assertEquals((shown.axioms, shown.axiomsWarn, shown.done, shown.percent), ("", false, false, 30))
  }
