package kolla.elab

import com.sun.net.httpserver.{HttpExchange, HttpServer}
import java.net.InetSocketAddress
import java.nio.file.{Files, Path}
import java.util.concurrent.Executors

/** Serves the web bundle and turns posted Lean source into a pruned export.
  *
  *   POST /api/export   Lean source in, export out
  *   GET  /...          the bundle directory
  *
  * The page learns that it has a server from the page itself: `index.html` is
  * served with the toolchain and the matching kernel profile written onto its
  * `<body>`. Asking with a request instead would have the same page, published
  * as static files, log a failed request on every load.
  *
  * The server is not trusted by the page: it returns an export, and the page
  * checks that export with its own kernel. What the server is trusted with is
  * the machine it runs on, because elaborating Lean executes the source. So it
  * accepts source only from its own page:
  *
  *   - `Host` must be the address it was started on, which is what stops a
  *     hostile site from reaching it through a DNS name that resolves here;
  *   - `Origin`, when a browser sends one, must be that same address;
  *   - the body must be `text/x-lean`, a content type no HTML form can send
  *     and no cross-origin script can send without a preflight this server
  *     does not answer.
  *
  * Those hold a web page in the same browser at bay. They do nothing about
  * someone who can reach the port directly, which is why it binds to loopback
  * unless told otherwise.
  */
final class Server(
    host: String,
    requestedPort: Int,
    bundle: Path,
    toolchain: String,
    profile: String,
    elaborate: String => Either[Failure, Array[Byte]],
    maxSourceBytes: Int = Server.defaultMaxSourceBytes
):
  private val http = HttpServer.create(new InetSocketAddress(host, requestedPort), 0)
  // Each request is up to three Lean processes; two at a time is enough for a
  // page with one person in front of it.
  private val pool = Executors.newFixedThreadPool(2)
  http.setExecutor(pool)
  http.createContext("/", (ex: HttpExchange) => handle(ex))

  def port: Int = http.getAddress.getPort

  def start(): Unit = http.start()

  def stop(): Unit =
    http.stop(0)
    pool.shutdownNow()
    ()

  private def handle(ex: HttpExchange): Unit =
    try
      val path = ex.getRequestURI.getPath
      if !Server.hostAllowed(header(ex, "Host"), host, port) then text(ex, 403, "this server answers only on its own address")
      else
        (ex.getRequestMethod, path) match
          case ("POST", "/api/export") => exportSource(ex)
          case ("GET", _)              => static(ex, path)
          case _                       => text(ex, 405, "method not allowed")
    catch case e: Throwable => text(ex, 500, s"server error: ${e.getMessage}")
    finally ex.close()

  private def exportSource(ex: HttpExchange): Unit =
    val origin = header(ex, "Origin")
    if origin.exists(o => !Server.originAllowed(o, host, port)) then text(ex, 403, "cross-origin requests are refused")
    else if !header(ex, "Content-Type").exists(Server.isLean) then
      text(ex, 415, s"send the source as ${Server.leanContentType}")
    else
      val body = ex.getRequestBody.readNBytes(maxSourceBytes + 1)
      if body.length > maxSourceBytes then text(ex, 413, s"the source is larger than $maxSourceBytes bytes")
      else
        elaborate(new String(body, "UTF-8")) match
          case Right(bytes)                    => send(ex, 200, "application/x-ndjson", bytes)
          case Left(Failure.Rejected(m))       => text(ex, 422, m)
          case Left(Failure.Empty)             => text(ex, 422, "the source declares nothing to check")
          case Left(Failure.TimedOut(step))    => text(ex, 504, s"$step did not finish in time")
          case Left(Failure.Broken(step, why)) => text(ex, 500, s"$step failed: $why")

  private def static(ex: HttpExchange, path: String): Unit =
    Server.resolve(bundle, path) match
      case Some(file) if Files.isRegularFile(file) =>
        val name  = file.getFileName.toString
        val bytes = Files.readAllBytes(file)
        val body =
          if name == "index.html" then Server.announce(new String(bytes, "UTF-8"), toolchain, profile).getBytes("UTF-8")
          else bytes
        send(ex, 200, Server.contentType(name), body)
      case _ => text(ex, 404, "not found")

  private def header(ex: HttpExchange, name: String): Option[String] =
    Option(ex.getRequestHeaders.getFirst(name))

  private def text(ex: HttpExchange, status: Int, message: String): Unit =
    send(ex, status, "text/plain; charset=utf-8", message.getBytes("UTF-8"))

  private def send(ex: HttpExchange, status: Int, contentType: String, body: Array[Byte]): Unit =
    ex.getResponseHeaders.set("Content-Type", contentType)
    ex.getResponseHeaders.set("Cache-Control", "no-store")
    ex.sendResponseHeaders(status, if body.isEmpty then -1 else body.length.toLong)
    if body.nonEmpty then ex.getResponseBody.write(body)

object Server:

  /** A megabyte of source is far more than a page is for, and bounds what one
    * request can make Lean do.
    */
  val defaultMaxSourceBytes: Int = 1 << 20

  val leanContentType = "text/x-lean"

  def isLean(contentType: String): Boolean =
    contentType.takeWhile(_ != ';').trim.equalsIgnoreCase(leanContentType)

  /** The names this server may be addressed by: the host it bound, and for a
    * loopback bind both spellings of loopback.
    */
  def names(host: String): List[String] =
    if host == "127.0.0.1" || host == "localhost" then List("127.0.0.1", "localhost") else List(host)

  def hostAllowed(hostHeader: Option[String], host: String, port: Int): Boolean =
    hostHeader.exists(h => names(host).exists(n => h.equalsIgnoreCase(s"$n:$port")))

  def originAllowed(origin: String, host: String, port: Int): Boolean =
    names(host).exists(n => origin.equalsIgnoreCase(s"http://$n:$port"))

  /** The file a request path names, or nothing if it leaves the bundle. */
  def resolve(bundle: Path, requestPath: String): Option[Path] =
    val root = bundle.toAbsolutePath.normalize
    val rel  = if requestPath == "/" then "index.html" else requestPath.dropWhile(_ == '/')
    val file = root.resolve(rel).normalize
    if file.startsWith(root) && file != root then Some(file) else None

  def contentType(name: String): String =
    if name.endsWith(".html") then "text/html; charset=utf-8"
    else if name.endsWith(".js") then "text/javascript; charset=utf-8"
    else if name.endsWith(".map") then "application/json"
    else "application/octet-stream"

  /** The attributes the page reads to find out it has a server. */
  val toolchainAttribute = "data-kolla-toolchain"
  val profileAttribute   = "data-kolla-profile"

  /** `index.html` with the toolchain and profile on its `<body>`.
    *
    * A page with no bare `<body>` tag comes back unchanged, and then simply
    * does not offer elaboration.
    */
  def announce(html: String, toolchain: String, profile: String): String =
    def attr(s: String) = s.replace("&", "&amp;").replace("\"", "&quot;").replace("<", "&lt;")
    val tag = s"""<body $toolchainAttribute="${attr(toolchain)}" $profileAttribute="${attr(profile)}">"""
    val at  = html.indexOf("<body>")
    if at < 0 then html else html.substring(0, at) + tag + html.substring(at + "<body>".length)
