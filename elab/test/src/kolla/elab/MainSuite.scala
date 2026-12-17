package kolla.elab

import java.nio.file.Paths

class MainSuite extends munit.FunSuite:

  test("the defaults bind loopback and elaborate with the newest profile's release") {
    val o = Main.parse(Nil).toOption.get
    assertEquals(o.host, "127.0.0.1")
    assertEquals(o.toolchain, s"leanprover/lean4:${kolla.kernel.KernelProfile.default.release}")
  }

  test("the default exporter is the one difftest provisions for the toolchain") {
    val o = Main.parse(List("--toolchain", "leanprover/lean4:v4.27.0")).toOption.get
    assertEquals(
      o.exporterPath,
      Paths.get(".difftest/leanprover-lean4-v4.27.0/lean4export/.lake/build/bin/lean4export")
    )
    assertEquals(Main.parse(List("--exporter", "/x/lean4export")).toOption.get.exporterPath, Paths.get("/x/lean4export"))
  }

  test("options are read, and a bad one is named") {
    val o = Main.parse(List("--port", "9000", "--timeout", "5000", "--bundle", "b")).toOption.get
    assertEquals((o.port, o.timeoutMillis, o.bundle), (9000, 5000L, Paths.get("b")))
    assertEquals(Main.parse(List("--port", "x")), Left("--port: not a number: x"))
    assertEquals(Main.parse(List("--nope")), Left("unknown or incomplete option: --nope"))
    assertEquals(Main.parse(List("--port")), Left("unknown or incomplete option: --port"))
  }

  test("the export command names the module, then the declarations after --") {
    val cfg = Config("t", Paths.get("/x/lean4export"), Paths.get("ListDecls.lean"))
    assertEquals(Elaborate.exportCommand(cfg, List("a", "b")), Seq("/x/lean4export", "Snippet", "--", "a", "b"))
  }
