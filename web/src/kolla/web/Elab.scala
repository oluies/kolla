package kolla.web

import scala.scalajs.js

/** The page's side of the elaboration server (`kolla.elab`).
  *
  * A page served by that server can take Lean source: the server elaborates it
  * and returns a pruned export, and the page then checks that export exactly as
  * it checks a pasted one. The server is asked for an export, never for a
  * verdict, so a wrong or dishonest server can make the page check the wrong
  * thing but cannot make it accept something the kernel rejects.
  *
  * A page served from anywhere else has no such server and stays the page it
  * was.
  */
object Elab:

  /** The content type the server insists on; see `kolla.elab.Server`. */
  val leanContentType = "text/x-lean"

  final case class Info(toolchain: String, profile: String)

  /** What the page says when the server did not return an export.
    *
    * The first string is the status line and the second is the detail under
    * it. 422 is the server's word for "Lean said no", and then the body is
    * Lean's own messages, which are the thing to show.
    */
  def failure(status: Int, body: String): (String, String) =
    status match
      case 422 => ("Lean did not accept the source", body)
      case 504 => ("elaboration ran out of time", body)
      case 413 => ("the source is too large for the server", body)
      case _   => (s"the server answered $status", body)

  /** The server behind this page, if `kolla.elab.Server` wrote one onto it.
    *
    * Read from the page rather than asked for: a statically published copy of
    * the same bundle has no server, and should not have to make a request that
    * fails to find that out.
    */
  def server(): Option[Info] =
    def attribute(name: String): Option[String] =
      val v = document.body.getAttribute(name)
      if v == null || js.typeOf(v) != "string" then None else Some(v.asInstanceOf[String]).filter(_.nonEmpty)
    for
      toolchain <- attribute("data-kolla-toolchain")
      profile   <- attribute("data-kolla-profile")
    yield Info(toolchain, profile)

  /** Sends source for elaboration. Exactly one of the callbacks is called. */
  def elaborate(source: String)(exported: String => Unit, failed: (String, String) => Unit): Unit =
    val request = js.Dynamic.literal(
      method = "POST",
      headers = js.Dynamic.literal("Content-Type" -> leanContentType),
      body = source
    )
    val done = andThen(js.Dynamic.global.fetch("api/export", request)) { r =>
      andThen(r.text()) { t =>
        val body = t.asInstanceOf[String]
        if r.ok.asInstanceOf[Boolean] then exported(body)
        else
          val (status, detail) = failure(r.status.asInstanceOf[Int], body)
          failed(status, detail)
      }
    }
    orElse(done)(e => failed("could not reach the elaboration server", String.valueOf(e)))

  private def andThen(p: js.Dynamic)(f: js.Dynamic => Any): js.Dynamic =
    val g: js.Function1[js.Dynamic, js.Any] = v => f(v).asInstanceOf[js.Any]
    p.applyDynamic("then")(g)

  private def orElse(p: js.Dynamic)(f: js.Dynamic => Unit): js.Dynamic =
    val g: js.Function1[js.Dynamic, js.Any] = e => { f(e); js.undefined }
    p.applyDynamic("catch")(g)
