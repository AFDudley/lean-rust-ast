import RustAst.Ast

/-!
  `RustAst.Cert`: kernel-checked safety and completeness certificates for rendered Rust modules.

  A `ModuleCert m required` packages two proofs:
  1. `m.isSafe = true` (no top-level `unsafe fn` item), lifted to rendered lines by
     `ModuleCert.no_unsafe_lines`.
  2. Every name in `required` is declared by some item in `m`, lifted to rendered lines by
     `ModuleCert.required_rendered` and to the final rendered module string by
     `ModuleCert.required_in_rendered`, so a dropped item cannot be certified.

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
  | .useDecl _ p .unaliased => p
  | .useDecl _ _ (.aliased a) => a

/-- Top-level declaration names in a module, in item order. -/
def RustModule.declNames (m : RustModule) : List NonEmptyString :=
  m.items.map RustItem.declName

/-- Kernel-checked certificate that `m` has no `unsafe fn` item and declares every name in `required`.
    Enforces: INV-RAST-01 -/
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
  rcases i with _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _, _ | _⟩ <;>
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

private theorem intercalate_mem_isInfix (sep : String) {line : String} {lines : List String}
    (h : line ∈ lines) : line.toList <:+: (String.intercalate sep lines).toList := by
  induction lines with
  | nil => cases h
  | cons hd tl ih =>
      cases tl with
      | nil =>
          simp only [List.mem_singleton] at h
          subst h
          rw [String.intercalate_singleton]
          exact List.infix_refl line.toList
      | cons hd2 tl2 =>
          rw [String.intercalate_cons_cons]
          simp only [String.toList_append]
          cases h with
          | head =>
              exact List.IsInfix.trans (List.prefix_append _ _).isInfix (List.prefix_append _ _).isInfix
          | tail _ htl =>
              exact List.IsInfix.trans (ih htl) (List.suffix_append _ _).isInfix

/-- Every required name appears as a substring of the rendered module text. -/
theorem ModuleCert.required_in_rendered {m : RustModule} {req : List NonEmptyString}
    (cert : ModuleCert m req) (n : NonEmptyString) (hn : n ∈ req) :
    n.val.toList <:+: (renderRustModule m).val.toList := by
  obtain ⟨line, hline, hin⟩ := cert.required_rendered n hn
  have hbody : line.toList <:+: (String.intercalate "\n" (renderRustModuleLines m)).toList :=
    intercalate_mem_isInfix "\n" hline
  have htrail :
      (String.intercalate "\n" (renderRustModuleLines m)).toList <:+:
        (renderRustModule m).val.toList := by
    change (String.intercalate "\n" (renderRustModuleLines m)).toList <:+:
      (String.intercalate "\n" (renderRustModuleLines m) ++ "\n").toList
    rw [String.toList_append]
    exact (List.prefix_append _ _).isInfix
  exact List.IsInfix.trans hin (List.IsInfix.trans hbody htrail)

end RustAst
