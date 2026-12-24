import RustAst

open RustAst

private abbrev nes (s : String) (h : s ≠ "" := by decide) : NonEmptyString :=
  NonEmptyString.ofLiteral s h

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

-- NonEmptyString BEq checks (emptiness and value preservation are universally
-- proved by `NonEmptyString.parse_eq_none_iff` and `NonEmptyString.parse_val`).
example : (nes "alpha" == nes "alpha") = true := by decide
example : (nes "alpha" != nes "beta") = true := by decide

-- All 17 RustTy variants render to their expected Rust syntax.
private def rustTyCases : List (RustTy × String) :=
  [ (.unit, "()")
  , (.bool, "bool")
  , (.u8, "u8")
  , (.u16, "u16")
  , (.u32, "u32")
  , (.u64, "u64")
  , (.i16, "i16")
  , (.i32, "i32")
  , (.i64, "i64")
  , (.usize, "usize")
  , (.strRef, "&str")
  , (.string, "String")
  , (.byteSlice, "&[u8]")
  , (.vec .u8, "Vec<u8>")
  , (.named (nes "CustomType"), "CustomType")
  , (.option .i64, "Option<i64>")
  , (.result (.vec .u32) .string, "Result<Vec<u32>, String>")
  ]

example : rustTyCases.length = 17 := by decide
example : rustTyCases.all (fun (ty, expected) => renderRustTy ty == expected) = true := by decide

-- All 4 RustItem kinds render to their expected source lines at compile time.
example :
    renderRustItemLines
      (.constStr .pubCrate (nes "GREETING") (nes "hello \"world\"\\line\n\t\r\x01\x7f")) =
      ["pub(crate) const GREETING: &str = \"hello \\\"world\\\"\\\\line\\n\\t\\r\\x01\\x7f\";"] := by
  decide

example :
    renderRustItemLines
      (.structDef .pub_ [nes "Debug"] (nes "Point")
        [ { vis := .pub_, name := nes "x", ty := .i32 }
        , { vis := .priv_, name := nes "y", ty := .i32 }
        ]) =
      [ "#[derive(Debug)]"
      , "pub struct Point {"
      , "    pub x: i32,"
      , "    y: i32,"
      , "}"
      ] := by
  decide

example :
    renderRustItemLines
      (.enumDef .priv_ [] (nes "Event")
        [ { name := nes "Ping", fields := [] }
        , { name := nes "Data", fields := [{ vis := .pub_, name := nes "bytes", ty := .vec .u8 }] }
        ]) =
      [ "enum Event {"
      , "    Ping,"
      , "    Data { bytes: Vec<u8> },"
      , "}"
      ] := by
  decide

example :
    renderRustItemLines
      (.fnDef .pub_ .safe (nes "add")
        [ { name := nes "a", ty := .i16 }, { name := nes "b", ty := .i16 } ]
        .i16
        [ nes "a + b" ]) =
      [ "pub fn add(a: i16, b: i16) -> i16 {"
      , "    a + b"
      , "}"
      ] := by
  decide

-- Certificate acceptance and refusal.
example : sampleModule.isSafe = true := sampleCert.safe
example : (checkModuleCert sampleModule sampleRequired).isSome = true := by decide
example : (checkModuleCert sampleModule (sampleRequired ++ [nes "missing_item"])).isNone = true := by
  decide
example : unsafeModule.isSafe = false := by decide
example : (checkModuleCert unsafeModule [nes "raw_copy"]).isNone = true := by decide
example : (checkModuleCert unsafeModule []).isNone = true := by decide

private def compileModule : RustModule :=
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

-- Multiline header rendering check.
example : (renderRustModuleLines compileModule)[0]? = some "// Auto-generated sample module" := by
  decide
example : (renderRustModuleLines compileModule)[1]? = some "// Do not edit manually" := by
  decide

-- compileModule certificate check.
example : (checkModuleCert compileModule (sampleRequired ++ [nes "check_types"])).isSome = true := by
  decide

-- Full rendered output retains every required declaration name.
private theorem sample_summarize_in_rendered :
    (nes "summarize").val.toList <:+: (renderRustModule sampleModule).val.toList :=
  sampleCert.required_in_rendered (nes "summarize") (by decide)

def main : IO UInt32 := do
  IO.println "All lean-rust-ast tests passed."
  return 0
