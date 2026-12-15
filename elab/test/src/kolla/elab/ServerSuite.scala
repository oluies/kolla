package kolla.elab

import java.net.URI
import java.net.http.{HttpClient, HttpRequest, HttpResponse}
import java.nio.file.{Files, Path}

class ServerSuite extends munit.FunSuite:

  private val page = "<!doctype html>\n<html>\n<body>\n<script src=\"main.js\"></script>\n</body>\n</html>\n"

  /** A server on a free port, over a bundle holding one page, with the given
    * stand-in for Lean.
    */
  private def withServer[A](elaborate: String => Either[Failure, Array[Byte]], maxSourceBytes: Int = 1024)(
      body: (Server, Path) => A
  ): A =
    val dir = Files.createTempDirectory("kolla-elab-test")
    Files.write(dir.resolve("index.html"), page.getBytes("UTF-8"))
    Files.write(dir.getParent.resolve("kolla-elab-outside.txt"), "outside".getBytes("UTF-8"))
    val server = new Server("127.0.0.1", 0, dir, "leanprover/lean4:v4.35.0", "v4.35.0", elaborate, maxSourceBytes)
    server.start()
    try body(server, dir)
    finally
      server.stop()
      Files.deleteIfExists(dir.resolve("index.html"))
      Files.deleteIfExists(dir)
      Files.deleteIfExists(dir.getParent.resolve("kolla-elab-outside.txt"))

  private val client = HttpClient.newHttpClient()

  private def post(server: Server, source: String, headers: (String, String)*): HttpResponse[String] =
    val b = HttpRequest
      .newBuilder(URI.create(s"http://127.0.0.1:${server.port}/api/export"))
      .POST(HttpRequest.BodyPublishers.ofString(source))
    headers.foreach((k, v) => b.header(k, v))
    client.send(b.build(), HttpResponse.BodyHandlers.ofString())

  private def get(server: Server, path: String): HttpResponse[String] =
    client.send(
      HttpRequest.newBuilder(URI.create(s"http://127.0.0.1:${server.port}$path")).build(),
      HttpResponse.BodyHandlers.ofString()
    )

  private val lean = "Content-Type" -> Server.leanContentType

  test("source posted as text/x-lean reaches the elaborator and its export comes back") {
    var seen = ""
    withServer(s => { seen = s; Right("{\"meta\":{}}\n".getBytes("UTF-8")) }) { (server, _) =>
      val r = post(server, "theorem t : True := trivial", lean)
      assertEquals(r.statusCode, 200)
      assertEquals(r.body, "{\"meta\":{}}\n")
      assertEquals(seen, "theorem t : True := trivial")
    }
  }

  test("a source Lean rejects is a 422 carrying Lean's messages") {
    withServer(_ => Left(Failure.Rejected("Snippet.lean:1:0: error: no"))) { (server, _) =>
      val r = post(server, "x", lean)
      assertEquals(r.statusCode, 422)
      assertEquals(r.body, "Snippet.lean:1:0: error: no")
    }
  }

  test("a source that declares nothing is refused rather than exported") {
    withServer(_ => Left(Failure.Empty)) { (server, _) =>
      assertEquals(post(server, "#eval 1", lean).statusCode, 422)
    }
  }

  test("a timeout is a 504 and a broken step is a 500") {
    withServer(_ => Left(Failure.TimedOut("lean")))((server, _) => assertEquals(post(server, "x", lean).statusCode, 504))
    withServer(_ => Left(Failure.Broken("lean4export", "gone")))((server, _) =>
      assertEquals(post(server, "x", lean).statusCode, 500)
    )
  }

  // The three checks that keep another site's page from running code here.
  // In each the elaborator must not be reached at all.

  private def unreachable: String => Either[Failure, Array[Byte]] =
    _ => fail("the elaborator was reached")

  test("a body that is not text/x-lean never reaches the elaborator") {
    withServer(unreachable) { (server, _) =>
      assertEquals(post(server, "x", "Content-Type" -> "text/plain").statusCode, 415)
      assertEquals(post(server, "x").statusCode, 415)
    }
  }

  test("a request from another origin never reaches the elaborator") {
    withServer(unreachable) { (server, _) =>
      assertEquals(post(server, "x", lean, "Origin" -> "http://evil.example").statusCode, 403)
    }
  }

  test("a request from the server's own origin is accepted") {
    withServer(_ => Right(Array.emptyByteArray)) { (server, _) =>
      assertEquals(post(server, "x", lean, "Origin" -> s"http://127.0.0.1:${server.port}").statusCode, 200)
      assertEquals(post(server, "x", lean, "Origin" -> s"http://localhost:${server.port}").statusCode, 200)
    }
  }

  test("a source over the size limit never reaches the elaborator") {
    withServer(unreachable, maxSourceBytes = 8) { (server, _) =>
      assertEquals(post(server, "123456789", lean).statusCode, 413)
    }
  }

  test("the Host header has to be the address the server is on") {
    assert(Server.hostAllowed(Some("127.0.0.1:8080"), "127.0.0.1", 8080))
    assert(Server.hostAllowed(Some("localhost:8080"), "127.0.0.1", 8080))
    assert(!Server.hostAllowed(Some("evil.example:8080"), "127.0.0.1", 8080))
    assert(!Server.hostAllowed(Some("127.0.0.1:9090"), "127.0.0.1", 8080))
    assert(!Server.hostAllowed(None, "127.0.0.1", 8080))
    // A deliberate non-loopback bind answers to that name and not to loopback.
    assert(Server.hostAllowed(Some("box.lan:8080"), "box.lan", 8080))
    assert(!Server.hostAllowed(Some("localhost:8080"), "box.lan", 8080))
  }

  test("the page is served with the toolchain and profile on its body") {
    withServer(unreachable) { (server, _) =>
      val r = get(server, "/")
      assertEquals(r.statusCode, 200)
      assert(r.body.contains("""<body data-kolla-toolchain="leanprover/lean4:v4.35.0" data-kolla-profile="v4.35.0">"""), r.body)
    }
  }

  test("announce escapes what it writes and leaves a page without a body tag alone") {
    assert(Server.announce("<body>", "a\"b<c&d", "p").contains("""data-kolla-toolchain="a&quot;b&lt;c&amp;d""""))
    assertEquals(Server.announce("<p>no body</p>", "t", "p"), "<p>no body</p>")
  }

  test("a path cannot leave the bundle") {
    val root = Path.of("/srv/bundle")
    assertEquals(Server.resolve(root, "/"), Some(root.resolve("index.html")))
    assertEquals(Server.resolve(root, "/main.js"), Some(root.resolve("main.js")))
    assertEquals(Server.resolve(root, "/../secret"), None)
    assertEquals(Server.resolve(root, "/a/../../secret"), None)
    assertEquals(Server.resolve(root, "//etc/passwd"), Some(root.resolve("etc/passwd")))
    withServer(unreachable) { (server, _) =>
      assertEquals(get(server, "/../kolla-elab-outside.txt").statusCode, 404)
      assertEquals(get(server, "/missing.js").statusCode, 404)
    }
  }

  test("only GET and the one POST are served") {
    withServer(unreachable) { (server, _) =>
      val r = client.send(
        HttpRequest.newBuilder(URI.create(s"http://127.0.0.1:${server.port}/index.html")).DELETE().build(),
        HttpResponse.BodyHandlers.ofString()
      )
      assertEquals(r.statusCode, 405)
    }
  }
