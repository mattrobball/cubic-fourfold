module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism of schemes induces a ring equivalence on global sections of the top open. -/
theorem finite_groupoid_shear_tau_appTop_ringEquiv
    {P : Scheme.{u}} (τ : P ⟶ P)
    (hIso : IsIso τ) :
    ∃ (τRing : Γ(P, ⊤) ≃+* Γ(P, ⊤)),
      ∀ z, τRing z = τ.appTop.hom z := by
  let : IsIso τ := hIso
  have h₁ : (inv τ).appTop ≫ τ.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop τ (inv τ), IsIso.hom_inv_id]
    simp
  have h₂ : τ.appTop ≫ (inv τ).appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop (inv τ) τ, IsIso.inv_hom_id]
    simp
  let τRingIso : Γ(P, ⊤) ≅ Γ(P, ⊤) :=
    { hom := τ.appTop
      inv := (inv τ).appTop
      hom_inv_id := h₂
      inv_hom_id := h₁ }
  refine ⟨τRingIso.commRingCatIsoToRingEquiv, ?_⟩
  intro z
  change (τRingIso.commRingCatIsoToRingEquiv : Γ(P, ⊤) →+* Γ(P, ⊤)) z =
    τ.appTop.hom z
  rw [CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom]

end HodgeAtoms.Stack
