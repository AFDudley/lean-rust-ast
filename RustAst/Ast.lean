import RustAst.Types.Values

/-!
  `RustAst.Ast`: closed, typed Rust AST and deterministic line renderer.

  Rust items are built from typed AST nodes rather than raw string templates.
  `safeModule_no_unsafe` proves that any module passing `RustModule.isSafe` renders
  no line opening an `unsafe fn` declaration, at any visibility. Because item names,
  named types, and function body lines are caller-supplied text, `unsafe { ... }`
  blocks inside function bodies are outside the scope of `safeModule_no_unsafe`.
-/

namespace RustAst

/-- Item and struct-field visibility. -/
inductive RustVis
  | pub_
  | pubCrate
  | priv_
  deriving Repr, BEq, DecidableEq

/-- Rust type expressions. -/
inductive RustTy
  | unit
  | bool
  | u8
  | u16
  | u32
  | u64
  | i16
  | i32
  | i64
  | usize
  | strRef
  | string
  | byteSlice
  | vec (elem : RustTy)
  | named (name : NonEmptyString)
  | option (elem : RustTy)
  | result (ok err : RustTy)
  deriving Repr, BEq, DecidableEq

/-- Function safety qualifier. -/
inductive RustSafety
  | safe
  | unsafe_
  deriving Repr, BEq, DecidableEq

/-- Named field; `vis` is rendered in structs only (Rust forbids visibility modifiers on enum variant fields). -/
structure RustField where
  vis : RustVis
  name : NonEmptyString
  ty : RustTy
  deriving Repr, BEq, DecidableEq

/-- Function parameter. -/
structure RustParam where
  name : NonEmptyString
  ty : RustTy
  deriving Repr, BEq, DecidableEq

/-- Enum variant; an empty `fields` list renders a unit variant. -/
structure RustVariant where
  name : NonEmptyString
  fields : List RustField
  deriving Repr, BEq, DecidableEq

/-- Top-level Rust items. -/
inductive RustItem
  | constStr (vis : RustVis) (name val : NonEmptyString)
  | structDef (vis : RustVis) (derives : List NonEmptyString) (name : NonEmptyString)
      (fields : List RustField)
  | enumDef (vis : RustVis) (derives : List NonEmptyString) (name : NonEmptyString)
      (variants : List RustVariant)
  | fnDef (vis : RustVis) (safety : RustSafety) (name : NonEmptyString) (params : List RustParam)
      (ret : RustTy) (bodyLines : List NonEmptyString)
  deriving Repr, BEq, DecidableEq

/-- A Rust module: `header` is comment text, rendered behind `// ` on each line. -/
structure RustModule where
  header : NonEmptyString
  items : List RustItem
  deriving Repr, BEq, DecidableEq

/-- Visibility prefix, including its trailing space when non-empty. -/
def renderRustVis : RustVis → String
  | .pub_ => "pub "
  | .pubCrate => "pub(crate) "
  | .priv_ => ""

/-- Render a Rust type expression. -/
def renderRustTy : RustTy → String
  | .unit => "()"
  | .bool => "bool"
  | .u8 => "u8"
  | .u16 => "u16"
  | .u32 => "u32"
  | .u64 => "u64"
  | .i16 => "i16"
  | .i32 => "i32"
  | .i64 => "i64"
  | .usize => "usize"
  | .strRef => "&str"
  | .byteSlice => "&[u8]"
  | .string => "String"
  | .named n => n.val
  | .vec t => "Vec<" ++ renderRustTy t ++ ">"
  | .option t => "Option<" ++ renderRustTy t ++ ">"
  | .result t e => "Result<" ++ renderRustTy t ++ ", " ++ renderRustTy e ++ ">"

private def renderBinding (n : NonEmptyString) (t : RustTy) : String :=
  n.val ++ ": " ++ renderRustTy t

private def renderBlock (derives : List NonEmptyString) (head : String) (body : List String) :
    List String :=
  (if derives.isEmpty then [] else ["#[derive(" ++ ", ".intercalate (derives.map (·.val)) ++ ")]"])
    ++ (head ++ " {") :: body.map ("    " ++ ·) ++ ["}"]

private def renderVariantLine (v : RustVariant) : String :=
  v.name.val ++ if v.fields.isEmpty then "," else
    " { " ++ ", ".intercalate (v.fields.map fun f => renderBinding f.name f.ty) ++ " },"

/-- Convert a nibble (`0..15`) to its lowercase hexadecimal digit. -/
private def hexDigit (n : Nat) : Char :=
  if n < 10 then
    Char.ofNat ('0'.toNat + n)
  else
    Char.ofNat ('a'.toNat + (n - 10))

/-- Named single-character Rust string-literal escapes. -/
private def rustEscapeTable : List (Char × List Char) :=
  [ ('\\', ['\\', '\\'])
  , ('"', ['\\', '"'])
  , ('\n', ['\\', 'n'])
  , ('\r', ['\\', 'r'])
  , ('\t', ['\\', 't'])
  ]

/-- Escape a single character for use inside a Rust double-quoted string literal. -/
private def escapeRustChar (c : Char) : List Char :=
  match rustEscapeTable.lookup c with
  | some escaped => escaped
  | none =>
      let n := c.toNat
      if n < 0x20 ∨ c = '\x7f' then
        ['\\', 'x', hexDigit (n / 16), hexDigit (n % 16)]
      else
        [c]

/-- Quote a string as a Rust string literal (total, kernel-reducible). -/
def quoteRustString (s : String) : String :=
  String.ofList ('"' :: s.toList.flatMap escapeRustChar ++ ['"'])

private def splitLinesChars : List Char → List (List Char)
  | [] => [[]]
  | '\n' :: cs => [] :: splitLinesChars cs
  | c :: cs =>
      match splitLinesChars cs with
      | [] => [[c]]
      | cur :: rest => (c :: cur) :: rest

/-- Split a string on `'\n'`, matching `String.splitOn "\n"` (total, kernel-reducible). -/
def splitLines (s : String) : List String :=
  (splitLinesChars s.toList).map String.ofList

private theorem splitLinesChars_ne_nil (cs : List Char) : splitLinesChars cs ≠ [] := by
  induction cs with
  | nil => simp [splitLinesChars]
  | cons c cs ih =>
      by_cases h : c = '\n'
      · subst h
        simp [splitLinesChars]
      · cases cs' : splitLinesChars cs with
        | nil => exact absurd cs' ih
        | cons cur rest =>
            simp [splitLinesChars, cs']

private theorem splitLines_ne_nil (s : String) : splitLines s ≠ [] := by
  unfold splitLines
  simp [splitLinesChars_ne_nil]

/-- Render one top-level item as source lines. -/
def renderRustItemLines : RustItem → List String
  | .constStr v n s =>
      [renderRustVis v ++ "const " ++ n.val ++ ": &str = " ++ quoteRustString s.val ++ ";"]
  | .structDef v ds n fs =>
      renderBlock ds (renderRustVis v ++ "struct " ++ n.val)
        (fs.map fun f => renderRustVis f.vis ++ renderBinding f.name f.ty ++ ",")
  | .enumDef v ds n vs =>
      renderBlock ds (renderRustVis v ++ "enum " ++ n.val) (vs.map renderVariantLine)
  | .fnDef v s n ps r body =>
      renderBlock [] (renderRustVis v
        ++ (if s matches .unsafe_ then "unsafe fn " else "fn ") ++ n.val ++ "("
        ++ ", ".intercalate (ps.map fun p => renderBinding p.name p.ty) ++ ") -> " ++ renderRustTy r)
        (body.map (·.val))

/-- Render a module as source lines: header comment, then each item separated by a blank line. -/
def renderRustModuleLines (m : RustModule) : List String :=
  (splitLines m.header.val).map ("// " ++ ·) ++ m.items.flatMap ("" :: renderRustItemLines ·)

private theorem renderRustModule_body_ne_empty (m : RustModule) :
    String.intercalate "\n" (renderRustModuleLines m) ≠ "" := by
  unfold renderRustModuleLines
  cases hsplit : splitLines m.header.val with
  | nil => exact absurd hsplit (splitLines_ne_nil m.header.val)
  | cons h t =>
      cases hrest : t.map ("// " ++ ·) ++ m.items.flatMap ("" :: renderRustItemLines ·) with
      | nil =>
          simp only [List.map_cons, List.cons_append, hrest, String.intercalate_singleton]
          intro heq
          have := congrArg String.toList heq
          simp at this
      | cons r rs =>
          simp only [List.map_cons, List.cons_append, hrest, String.intercalate_cons_cons]
          intro heq
          have := congrArg String.toList heq
          simp at this

/-- Render a module as non-empty source text with a trailing newline. -/
def renderRustModule (m : RustModule) : NonEmptyString :=
  NonEmptyString.ofLiteral
    (String.intercalate "\n" (renderRustModuleLines m) ++ "\n")
    (by
      intro heq
      have hlist := congrArg String.toList heq
      simp only [String.toList_append, String.toList_empty, List.append_eq_nil_iff,
        String.toList_eq_nil_iff] at hlist
      exact renderRustModule_body_ne_empty m hlist.1)

/-- True iff no top-level item in `m` is an `unsafe fn`. -/
def RustModule.isSafe (m : RustModule) : Bool :=
  m.items.all (!· matches .fnDef _ .unsafe_ _ _ _ _)

/-- `line` opens an `unsafe fn` declaration at some visibility. -/
def OpensUnsafeFn (line : String) : Prop :=
  ∃ v, (renderRustVis v ++ "unsafe fn ").toList <+: line.toList

/-- A module of safe items renders no line opening an `unsafe fn` declaration. -/
theorem safeModule_no_unsafe (m : RustModule) (h : m.isSafe = true) :
    ∀ line ∈ renderRustModuleLines m, ¬ OpensUnsafeFn line := by
  simp only [renderRustModuleLines, List.mem_append, List.mem_map, List.mem_flatMap]
  rintro line (⟨_, _, rfl⟩ | ⟨i, hi, hl⟩) ⟨v, hv⟩
  · cases v <;> simp [renderRustVis] at hv
  · have hs := List.all_eq_true.mp h i hi
    revert line
    rcases i with ⟨w⟩ | ⟨w⟩ | ⟨w⟩ | ⟨w, _ | _⟩ <;> cases v <;> cases w <;>
      simp +contextual [renderRustItemLines, renderBlock, renderRustVis, or_imp] at hs ⊢

end RustAst
