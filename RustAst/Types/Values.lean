/-!
  `RustAst.Types.Values`: validated atomic value wrappers.

  `NonEmptyString` is a self-contained non-empty string type with a private
  constructor, compile-time literal construction (`ofLiteral`), total runtime
  parsing (`parse`), decidable equality, and lawful `BEq`.
-/

namespace RustAst

/-- A `String` guaranteed to be non-empty. -/
structure NonEmptyString where
  private mk ::
  val : String
  ne_empty : val ≠ ""

namespace NonEmptyString

@[ext]
theorem ext {a b : NonEmptyString} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

instance : BEq NonEmptyString where
  beq a b := a.val == b.val

instance : LawfulBEq NonEmptyString where
  rfl {a} := beq_self_eq_true a.val
  eq_of_beq h := ext (eq_of_beq h)

instance : DecidableEq NonEmptyString := fun a b =>
  if h : a.val = b.val then
    isTrue (ext h)
  else
    isFalse (fun hab => h (congrArg NonEmptyString.val hab))

instance : ToString NonEmptyString where
  toString s := s.val

instance : Repr NonEmptyString where
  reprPrec s p := Repr.addAppParen ("NonEmptyString.ofLiteral " ++ repr s.val) p

/-- Construct a `NonEmptyString` from a string literal verified at compile time. -/
def ofLiteral (s : String) (h : s ≠ "" := by decide) : NonEmptyString :=
  ⟨s, h⟩

/-- Parse an arbitrary `String` into a `NonEmptyString`, returning `none` if empty. -/
def parse (s : String) : Option NonEmptyString :=
  if h : s = "" then none else some ⟨s, h⟩

theorem parse_eq_none_iff (s : String) : parse s = none ↔ s = "" := by
  unfold parse
  split <;> simp [*]

theorem parse_val {s : String} {nes : NonEmptyString} (h : parse s = some nes) :
    nes.val = s := by
  unfold parse at h
  split at h
  · cases h
  · cases h
    rfl

end NonEmptyString

/-- A validated Rust fixed-array length (`< 2^64`). -/
structure ArrayLen where
  private mk ::
  val : Nat
  lt_bound : val < 2 ^ 64
  deriving BEq, DecidableEq, Repr
def ArrayLen.ofLiteral (n : Nat) (h : n < 2 ^ 64 := by decide) : ArrayLen := ⟨n, h⟩
def ArrayLen.parse (n : Nat) : Option ArrayLen := if h : n < 2 ^ 64 then some ⟨n, h⟩ else none

end RustAst
