package kolla.web

class ElabSuite extends munit.FunSuite:

  test("a 422 is Lean's refusal and shows Lean's own messages") {
    assertEquals(
      Elab.failure(422, "Snippet.lean:1:0: error: no"),
      ("Lean did not accept the source", "Snippet.lean:1:0: error: no")
    )
  }

  test("other failures name what happened rather than blaming the source") {
    assertEquals(Elab.failure(504, "lean did not finish in time")._1, "elaboration ran out of time")
    assertEquals(Elab.failure(413, "")._1, "the source is too large for the server")
    assertEquals(Elab.failure(500, "boom"), ("the server answered 500", "boom"))
  }
