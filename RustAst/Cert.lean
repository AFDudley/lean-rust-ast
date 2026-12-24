import RustAst.Ast

/-!
  `RustAst.Cert`: kernel-checked safety and completeness certificates for rendered Rust modules.

  A `ModuleCert m required` packages two proofs:
  1. `m.isSafe = true` (no top-level `unsafe fn` item), lifted to rendered lines by
     `ModuleCert.no_unsafe_lines`.
  2. Every name in `required` is declared by some item in `m`, lifted to rendered lines by
     `ModuleCert.required_rendered` so a dropped item cannot be certified.

  Certificates cover top-level `fnDef` safety qualifiers and declared item names only;
  they do not verify Rust type-checking, borrow-checking, or function-body semantics.
-/

namespace RustAst

/-- Top-level declaration name introduced by an item. -/
def RustItem.declName : RustItem → NonEmptyString
  | .constStr _ n _
  | .structDef _ _ n _
  | .enumDef _ _ n _
  | .fnDef _ _ n _ _ _ => n

/-- Top-level declaration names in a module, in item order. -/
def RustModule.declNames (m : RustModule) : List NonEmptyString :=
  m.items.map RustItem.declName

/-- Kernel-checked certificate that `m` has no `unsafe fn` item and declares every name in `required`. -/
structure ModuleCert (m : RustModule) (required : List NonEmptyString) : Type where
  safe : m.isSafe = true
  complete : ∀ n ∈ required, n ∈ m.declNames

/-- Decide both certificate obligations; returns `none` if `m` is unsafe or omits a required name. -/
def checkModuleCert (m : RustModule) (required : List NonEmptyString) :
    Option (ModuleCert m required) :=
  if h : m.isSafe = true ∧ ∀ n ∈ required, n ∈ m.declNames then
    some ⟨h.1, h.2⟩
  else
    none

/-- A certified module renders no line opening an `unsafe fn` declaration. -/
theorem ModuleCert.no_unsafe_lines {m : RustModule} {req : List NonEmptyString}
    (cert : ModuleCert m req) :
    ∀ line ∈ renderRustModuleLines m, ¬ OpensUnsafeFn line :=
  safeModule_no_unsafe m cert.safe

/-- Every item's declared name is in `m.declNames` and appears in some rendered line. -/
theorem ModuleCert.declName_subset_rendered {m : RustModule} {i : RustItem}
    (hi : i ∈ m.items) :
    i.declName ∈ m.declNames ∧
      ∃ line ∈ renderRustModuleLines m, i.declName.val.toList <:+: line.toList := by
  refine ⟨List.mem_map_of_mem hi, ?_⟩
  rcases i with _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
    refine ⟨?_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hi, .tail _ ?_⟩), ?_⟩ <;>
    first | (refine .tail _ ?_; exact .head _) | exact .head _ | skip
  all_goals
    simp only [String.toList_append, RustItem.declName] <;>
    repeat first
      | exact (List.suffix_append _ _).isInfix
      | refine List.IsInfix.trans ?_ (List.prefix_append _ _).isInfix

/-- Every required name appears in at least one rendered line of a certified module. -/
theorem ModuleCert.required_rendered {m : RustModule} {req : List NonEmptyString}
    (cert : ModuleCert m req) (n : NonEmptyString) (hn : n ∈ req) :
    ∃ line ∈ renderRustModuleLines m, n.val.toList <:+: line.toList := by
  obtain ⟨_, hi, rfl⟩ := List.mem_map.mp (cert.complete n hn)
  exact (declName_subset_rendered hi).2

end RustAst
