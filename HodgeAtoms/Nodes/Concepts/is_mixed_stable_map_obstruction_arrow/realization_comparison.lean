module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Compare two realized arrows through a common arrow, allowing the second
comparison to factor through a functor isomorphic to the identity. -/
theorem compare_realized_arrows_via_base_change
    {C D : Type*} [Category C] [Category D] {R₁ R₂ P₁ P₂ E₁ E₂ K₁ K₂ Z : C}
    {A A' : D} (R : D ⥤ C)
    (G : C ⥤ C) (u : G ≅ 𝟭 C)
    (r₁ : R₁ ⟶ P₁) (r₂ : R₂ ⟶ P₂)
    (e₁ : R₁ ≅ E₁) (e₂ : R₂ ≅ E₂)
    (p₁ : P₁ ≅ K₁) (p₂ : P₂ ≅ K₂)
    (m : K₁ ≅ Z) (j : K₂ ≅ Z) (k : G.obj K₂ ⟶ Z)
    (hj : j.hom = u.inv.app K₂ ≫ k)
    {b : G.obj E₂ ⟶ R.obj A} {t : A ⟶ A'} (hb : IsIso b) (ht : IsIso t)
    {φ₁ : E₁ ⟶ K₁} {φ₂ : E₂ ⟶ K₂} {ψ : R.obj A' ⟶ Z}
    (h₁ : e₁.hom ≫ φ₁ = r₁ ≫ p₁.hom) (h₂ : e₂.hom ≫ φ₂ = r₂ ≫ p₂.hom)
    (hε : ∃ ε : E₁ ≅ R.obj A', ε.hom ≫ ψ = φ₁ ≫ m.hom)
    (hbc : G.map φ₂ ≫ k = b ≫ R.map t ≫ ψ) :
    ∃ c : R₁ ≅ R₂, c.hom ≫ r₂ = r₁ ≫ (p₁ ≪≫ (m ≪≫ j.symm) ≪≫ p₂.symm).hom := by
  obtain ⟨ε, hε⟩ := hε
  let a₁ := e₁ ≪≫ ε
  let a₂ := e₂ ≪≫ (u.app E₂).symm ≪≫ asIso b ≪≫ R.mapIso (asIso t)
  have ha₁ : a₁.hom ≫ ψ = r₁ ≫ p₁.hom ≫ m.hom := by
    rw [show a₁.hom = e₁.hom ≫ ε.hom from rfl, Category.assoc, hε, ← Category.assoc, h₁,
      Category.assoc]
  have hn : u.inv.app E₂ ≫ G.map φ₂ = φ₂ ≫ u.inv.app K₂ := (u.inv.naturality φ₂).symm
  have ha₂ : a₂.hom ≫ ψ = r₂ ≫ p₂.hom ≫ j.hom := by
    change (e₂.hom ≫ u.inv.app E₂ ≫ b ≫ R.map t) ≫ ψ = _
    simp only [Category.assoc]
    rw [← hbc, ← Category.assoc (u.inv.app E₂), hn, Category.assoc φ₂,
      ← Category.assoc e₂.hom, h₂, Category.assoc, hj]
  refine ⟨a₁ ≪≫ a₂.symm, ?_⟩
  apply (cancel_mono (p₂.hom ≫ j.hom)).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← ha₂, Iso.inv_hom_id_assoc, ha₁]

end HodgeAtoms.Stack
