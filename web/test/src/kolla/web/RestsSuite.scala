package kolla.web

import kolla.kernel.*

class RestsSuite extends munit.FunSuite:

  private val prop = Expr.Sort(Level.zero)
  private def n(s: String): Name = Name.parse(s)

  private def axiom(name: String): ConstantInfo =
    ConstantInfo.AxiomInfo(AxiomVal(ConstantVal(n(name), Nil, prop), isUnsafe = false))

  private def thm(name: String, value: Expr): ConstantInfo =
    ConstantInfo.ThmInfo(TheoremVal(ConstantVal(n(name), Nil, prop), value, List(n(name))))

  private val usesSorry = Expr.Const(Axioms.sorry, Nil)

  test("an export with no axioms says so and does not warn") {
    val r = Rests.of(Environment.empty.addCore(thm("t", prop)))
    assertEquals(r.note, "no axioms in this export")
    assert(!r.warns)
  }

  test("Lean's own three axioms are named and do not warn") {
    val r = Rests.of(Environment.empty.addCore(axiom("propext")).addCore(axiom("Quot.sound")))
    assertEquals(r.note, "axioms in this export: Quot.sound, propext")
    assert(!r.warns)
  }

  test("a theorem left as sorry is named as not a proof") {
    // The case this exists for: the kernel accepts it like any other theorem.
    val env = Environment.empty.addCore(axiom("sorryAx")).addCore(thm("fermat", usesSorry))
    val r   = Rests.of(env)
    assert(r.warns)
    assertEquals(r.note, "axioms in this export: sorryAx\nNOT A PROOF: left as sorry in fermat")
  }

  test("sorryAx that nothing uses is declared but is not a warning") {
    // A whole-library export declares it whether or not anything rests on it.
    val r = Rests.of(Environment.empty.addCore(axiom("sorryAx")).addCore(thm("t", prop)))
    assert(!r.warns)
    assertEquals(r.note, "axioms in this export: sorryAx")
  }

  test("many users of sorry are counted rather than all listed") {
    val env = (1 to 8).foldLeft(Environment.empty.addCore(axiom("sorryAx")))((e, i) => e.addCore(thm(s"t$i", usesSorry)))
    assert(clue(Rests.of(env).note).endsWith("left as sorry in t1, t2, t3, t4, t5 and 3 more"))
  }

  test("an axiom the source adds itself is reported as outside the trust base") {
    val r = Rests.of(Environment.empty.addCore(axiom("my_axiom")).addCore(axiom("propext")))
    assert(r.warns)
    assert(clue(r.note).endsWith("outside Lean's trust base: my_axiom"))
  }
