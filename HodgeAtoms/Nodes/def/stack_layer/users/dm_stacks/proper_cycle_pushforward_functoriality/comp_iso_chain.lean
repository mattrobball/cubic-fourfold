module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Pasting two factorization squares in a bicategory
-/

@[expose] public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe w v u

/-- In a bicategory, let `i : a ⟶ x`, `p : x ⟶ y`, `q : y ⟶ z`, `r₁ : a ⟶ b`, `i₁ : b ⟶ y`,
`r₂ : b ⟶ c`, `i₂ : c ⟶ z`, `t : a ⟶ d`, `j : d ⟶ z` be 1-morphisms with invertible 2-morphisms
`t ≫ j ≅ i ≫ (p ≫ q)`, `r₁ ≫ i₁ ≅ i ≫ p` and `r₂ ≫ i₂ ≅ i₁ ≫ q`. Then `t ≫ j` is isomorphic to
`r₁ ≫ (r₂ ≫ i₂)` and to `(r₁ ≫ r₂) ≫ i₂`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.comp_iso_chain"]
theorem compIsoChain {𝔅 : Type u} [Bicategory.{w, v} 𝔅] {a b c d x y z : 𝔅}
    {i : a ⟶ x} {p : x ⟶ y} {q : y ⟶ z} {r₁ : a ⟶ b} {i₁ : b ⟶ y} {r₂ : b ⟶ c} {i₂ : c ⟶ z}
    {t : a ⟶ d} {j : d ⟶ z}
    (e : t ≫ j ≅ i ≫ (p ≫ q)) (e₁ : r₁ ≫ i₁ ≅ i ≫ p) (e₂ : r₂ ≫ i₂ ≅ i₁ ≫ q) :
    Nonempty (t ≫ j ≅ r₁ ≫ (r₂ ≫ i₂)) ∧ Nonempty (t ≫ j ≅ (r₁ ≫ r₂) ≫ i₂) := by
  let c₁ : t ≫ j ≅ r₁ ≫ (r₂ ≫ i₂) :=
    e ≪≫ (α_ i p q).symm ≪≫ whiskerRightIso e₁.symm q ≪≫ α_ r₁ i₁ q ≪≫
      whiskerLeftIso r₁ e₂.symm
  exact ⟨⟨c₁⟩, ⟨c₁ ≪≫ (α_ r₁ r₂ i₂).symm⟩⟩

end HodgeAtoms.Stack
