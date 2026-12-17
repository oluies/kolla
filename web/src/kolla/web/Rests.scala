package kolla.web

import kolla.kernel.{Axioms, ConstantInfo, Environment, Name}

/** What the checked export rests on, shown under the verdict.
  *
  * "Accepted" says every declaration follows from what the file declared. It
  * does not say what the file declared: `sorry` elaborates to the `sorryAx`
  * axiom, so `theorem t : 1 = 2 := sorry` is accepted like any proof. On a page
  * that takes Lean source that is the first thing a reader would get wrong, so
  * the axioms are named next to the verdict (docs/semantics.md A1).
  *
  * The report is about the file rather than one declaration, because the page
  * is not told which declarations are the reader's. `sorryAx` is reported by
  * who uses it, not by its presence: an export of a whole library declares it
  * without anything resting on it.
  */
final case class Rests(axioms: Vector[Name], sorryUsers: Vector[Name]):

  /** Axioms outside Lean's trust base, `sorryAx` aside. */
  def unusual: Vector[Name] = axioms.filterNot(a => Axioms.standard.contains(a) || a == Axioms.sorry)

  /** Whether a reader should look twice before taking "accepted" as "proved". */
  def warns: Boolean = sorryUsers.nonEmpty || unusual.nonEmpty

  def note: String =
    val declared =
      if axioms.isEmpty then "no axioms in this export"
      else s"axioms in this export: ${axioms.mkString(", ")}"
    val sorry =
      if sorryUsers.isEmpty then Nil
      else
        val shown = sorryUsers.take(Rests.shown).mkString(", ")
        val more  = if sorryUsers.length > Rests.shown then s" and ${sorryUsers.length - Rests.shown} more" else ""
        List(s"NOT A PROOF: left as sorry in $shown$more")
    val outside =
      if unusual.isEmpty then Nil else List(s"outside Lean's trust base: ${unusual.mkString(", ")}")
    (declared :: sorry ::: outside).mkString("\n")

object Rests:

  /** How many users of `sorryAx` are named before the rest are counted. */
  val shown = 5

  def of(env: Environment): Rests =
    val axioms = env.declarations.collect { case a: ConstantInfo.AxiomInfo => a.name }.sortBy(_.toString)
    val users =
      if !axioms.contains(Axioms.sorry) then Vector.empty
      else
        env.declarations
          .filter(d => d.name != Axioms.sorry && Axioms.referencesOf(d).contains(Axioms.sorry))
          .map(_.name)
    Rests(axioms, users)
