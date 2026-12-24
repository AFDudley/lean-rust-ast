import RustAst

open RustAst

private abbrev nes (s : String) (h : s ≠ "" := by decide) : NonEmptyString :=
  NonEmptyString.ofLiteral s h

private def expectEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL [{label}]\n  expected: {repr expected}\n  actual:   {repr actual}"

private def expectTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL [{label}]: expected true, got false"

-- Compile-time theorem and certificate checks
private def sampleRequired : List NonEmptyString :=
  [nes "VERSION", nes "Packet", nes "Outcome", nes "summarize"]

private def sampleModule : RustModule :=
  { header := nes "Auto-generated sample module\nDo not edit manually"
    items :=
      [ .constStr .pub_ (nes "VERSION") (nes "0.1.0")
      , .structDef .pub_ [nes "Debug", nes "Clone", nes "PartialEq", nes "Eq"] (nes "Packet")
          [ { vis := .pub_, name := nes "seq", ty := .u64 }
          , { vis := .pub_, name := nes "flags", ty := .u16 }
          , { vis := .pub_, name := nes "payload", ty := .vec .u8 }
          , { vis := .pubCrate, name := nes "tag", ty := .option .string }
          ]
      , .enumDef .pub_ [nes "Debug", nes "Clone", nes "PartialEq", nes "Eq"] (nes "Outcome")
          [ { name := nes "Empty", fields := [] }
          , { name := nes "Summary"
              fields :=
                [ { vis := .priv_, name := nes "count", ty := .usize }
                , { vis := .priv_, name := nes "note", ty := .string }
                ] }
          ]
      , .fnDef .pub_ .safe (nes "summarize")
          [ { name := nes "packet", ty := .named (nes "Packet") } ]
          (.result (.named (nes "Outcome")) .string)
          [ nes "if packet.payload.is_empty() {"
          , nes "    Ok(Outcome::Empty)"
          , nes "} else {"
          , nes "    let note = packet.tag.unwrap_or_else(|| VERSION.to_string());"
          , nes "    Ok(Outcome::Summary { count: packet.payload.len(), note })"
          , nes "}"
          ]
      ] }

private def sampleCert : ModuleCert sampleModule sampleRequired :=
  { safe := by decide
    complete := by decide }

private theorem sample_nonempty : renderRustModule sampleModule ≠ "" :=
  renderRustModule_nonempty sampleModule

private theorem sample_no_unsafe :
    ∀ line ∈ renderRustModuleLines sampleModule, ¬ OpensUnsafeFn line :=
  sampleCert.no_unsafe_lines

private theorem sample_has_summarize :
    ∃ line ∈ renderRustModuleLines sampleModule,
      (nes "summarize").val.toList <:+: line.toList :=
  sampleCert.required_rendered (nes "summarize") (by decide)

private def unsafeModule : RustModule :=
  { header := nes "Unsafe sample"
    items :=
      [ .fnDef .pub_ .unsafe_ (nes "raw_copy")
          [ { name := nes "n", ty := .usize } ]
          .unit
          [ nes "let _ = n;" ]
      ] }

private theorem unsafeModule_opens_unsafe_fn :
    ∃ line ∈ renderRustModuleLines unsafeModule, OpensUnsafeFn line := by
  refine ⟨"pub unsafe fn raw_copy(n: usize) -> () {", ?_, .pub_, by decide⟩
  exact List.mem_append_right _ (by decide)

private def testNonEmptyString : IO Unit := do
  expectTrue "parse empty returns none" (NonEmptyString.parse "" == none)
  match NonEmptyString.parse "alpha" with
  | none => throw <| IO.userError "FAIL [parse non-empty]: got none"
  | some s =>
      expectEq "parse val" s.val "alpha"
      expectTrue "BEq matches ofLiteral" (s == nes "alpha")
      expectTrue "BEq distinguishes values" (s != nes "beta")

private def testAll17RustTyVariants : IO Unit := do
  let cases : List (String × RustTy × String) :=
    [ ("unit", .unit, "()")
    , ("bool", .bool, "bool")
    , ("u8", .u8, "u8")
    , ("u16", .u16, "u16")
    , ("u32", .u32, "u32")
    , ("u64", .u64, "u64")
    , ("i16", .i16, "i16")
    , ("i32", .i32, "i32")
    , ("i64", .i64, "i64")
    , ("usize", .usize, "usize")
    , ("strRef", .strRef, "&str")
    , ("string", .string, "String")
    , ("byteSlice", .byteSlice, "&[u8]")
    , ("vec", .vec .u8, "Vec<u8>")
    , ("named", .named (nes "CustomType"), "CustomType")
    , ("option", .option .i64, "Option<i64>")
    , ("result", .result (.vec .u32) .string, "Result<Vec<u32>, String>")
    ]
  expectEq "exactly 17 RustTy variants tested" cases.length 17
  for (label, ty, expected) in cases do
    expectEq s!"RustTy.{label}" (renderRustTy ty) expected

private def testAll4RustItemKinds : IO Unit := do
  let constLines := renderRustItemLines (.constStr .pubCrate (nes "GREETING") (nes "hello \"world\""))
  expectEq "constStr render" constLines
    ["pub(crate) const GREETING: &str = \"hello \\\"world\\\"\";"]

  let structLines := renderRustItemLines
    (.structDef .pub_ [nes "Debug"] (nes "Point")
      [ { vis := .pub_, name := nes "x", ty := .i32 }
      , { vis := .priv_, name := nes "y", ty := .i32 }
      ])
  expectEq "structDef render" structLines
    [ "#[derive(Debug)]"
    , "pub struct Point {"
    , "    pub x: i32,"
    , "    y: i32,"
    , "}"
    ]

  let enumLines := renderRustItemLines
    (.enumDef .priv_ [] (nes "Event")
      [ { name := nes "Ping", fields := [] }
      , { name := nes "Data", fields := [{ vis := .pub_, name := nes "bytes", ty := .vec .u8 }] }
      ])
  expectEq "enumDef render" enumLines
    [ "enum Event {"
    , "    Ping,"
    , "    Data { bytes: Vec<u8> },"
    , "}"
    ]

  let fnLines := renderRustItemLines
    (.fnDef .pub_ .safe (nes "add")
      [ { name := nes "a", ty := .i16 }, { name := nes "b", ty := .i16 } ]
      .i16
      [ nes "a + b" ])
  expectEq "fnDef render" fnLines
    [ "pub fn add(a: i16, b: i16) -> i16 {"
    , "    a + b"
    , "}"
    ]

private def testModuleCertChecks : IO Unit := do
  -- Reference compile-time theorem proofs so they are live in the test binary
  let _ := sample_nonempty
  let _ := sample_no_unsafe
  let _ := sample_has_summarize
  let _ := unsafeModule_opens_unsafe_fn

  -- Acceptance
  match checkModuleCert sampleModule sampleRequired with
  | none => throw <| IO.userError "FAIL [cert acceptance]: expected some cert"
  | some cert =>
      let _ : sampleModule.isSafe = true := cert.safe
      expectEq "sampleModule.isSafe" sampleModule.isSafe true

  -- Refusal on missing required name
  let missingReq := sampleRequired ++ [nes "missing_item"]
  expectTrue "cert refuses missing required name"
    (checkModuleCert sampleModule missingReq |>.isNone)

  -- Refusal on unsafe fn module (even when required names are satisfied)
  expectEq "unsafeModule.isSafe is false" unsafeModule.isSafe false
  expectTrue "cert refuses unsafe fn module"
    (checkModuleCert unsafeModule [nes "raw_copy"] |>.isNone)
  expectTrue "cert refuses unsafe fn module with empty required list"
    (checkModuleCert unsafeModule [] |>.isNone)

  -- Multiline header rendering
  let lines := renderRustModuleLines sampleModule
  expectEq "header line 1" lines[0]? (some "// Auto-generated sample module")
  expectEq "header line 2" lines[1]? (some "// Do not edit manually")

private def testRustcCompileIfAvailable : IO Unit := do
  let rustcCheck ←
    try
      let out ← IO.Process.output { cmd := "rustc", args := #["--version"] }
      pure (out.exitCode == 0)
    catch _ =>
      pure false
  if !rustcCheck then
    IO.println "SKIP [rustc compile]: rustc not found on PATH"
    return

  -- Render a comprehensive module exercising all 4 item kinds and diverse types
  let compileModule : RustModule :=
    { header := sampleModule.header
      items := sampleModule.items ++
        [ .fnDef .pub_ .safe (nes "check_types")
            [ { name := nes "flag", ty := .bool }
            , { name := nes "a", ty := .u8 }
            , { name := nes "b", ty := .u32 }
            , { name := nes "c", ty := .i16 }
            , { name := nes "d", ty := .i32 }
            , { name := nes "e", ty := .i64 }
            , { name := nes "s", ty := .strRef }
            , { name := nes "raw", ty := .byteSlice }
            ]
            .unit
            [ nes "let _ = (flag, a, b, c, d, e, s, raw);" ]
        ] }

  expectTrue "rustc compileModule certified"
    (checkModuleCert compileModule (sampleRequired ++ [nes "check_types"]) |>.isSome)

  let stamp ← IO.monoNanosNow
  let rsPath : System.FilePath := s!"/tmp/lean_rust_ast_test_{stamp}.rs"
  let rlibPath : System.FilePath := s!"/tmp/lib_lean_rust_ast_test_{stamp}.rlib"
  IO.FS.writeFile rsPath (renderRustModule compileModule ++ "\n")
  try
    let out ← IO.Process.output
      { cmd := "rustc"
        args := #["--crate-type", "lib", "--edition", "2021", "-D", "warnings",
                  "-o", rlibPath.toString, rsPath.toString] }
    if out.exitCode != 0 then
      throw <| IO.userError s!"FAIL [rustc compile] exit={out.exitCode}:\n{out.stderr}"
    IO.println "PASS [rustc compile]: rendered module compiled cleanly with rustc -D warnings"
  finally
    try IO.FS.removeFile rsPath catch _ => pure ()
    try IO.FS.removeFile rlibPath catch _ => pure ()

def main : IO UInt32 := do
  testNonEmptyString
  testAll17RustTyVariants
  testAll4RustItemKinds
  testModuleCertChecks
  testRustcCompileIfAvailable
  IO.println "All lean-rust-ast tests passed."
  return 0
