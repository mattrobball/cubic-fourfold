module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Basic

public section

open CategoryTheory
namespace HodgeAtoms

/-- Transport a realization of an arrow across a base change with the specified
comparison of resolutions, direct image comparison and change of presentation. -/
theorem verticalRealizedArrow
    {C C' D : Type*} [Category C] [Category C'] [Category D] (G : C ⥤ C') (R : D ⥤ C')
    {Q₁ P₁ E₁ K₁ : C} {Q₂ P₂ E₂ K₂ : C'} {A A' : D}
    (r₁ : Q₁ ⟶ P₁) (r₂ : Q₂ ⟶ P₂) (e₁ : Q₁ ≅ E₁)
    (p₁ : P₁ ≅ K₁) (p₂ : P₂ ≅ K₂) (φ₁ : E₁ ⟶ K₁) (φ₂ : E₂ ⟶ K₂)
    (h₁ : e₁.hom ≫ φ₁ = r₁ ≫ p₁.hom)
    (b : G.obj E₁ ⟶ R.obj A) (t : A ⟶ A') (hb : IsIso b) (ht : IsIso t)
    (φ' : R.obj A' ⟶ G.obj K₁) (hbc : G.map φ₁ = b ≫ R.map t ≫ φ')
    (m : G.obj K₁ ⟶ K₂) (hε : ∃ ε : R.obj A' ≅ E₂, ε.hom ≫ φ₂ = φ' ≫ m)
    (d : G.obj P₁ ⟶ P₂) (hd : G.map p₁.hom ≫ m = d ≫ p₂.hom)
    (c : G.obj Q₁ ≅ Q₂) (hc : c.hom ≫ r₂ = G.map r₁ ≫ d) :
    ∃ e₂ : Q₂ ≅ E₂, e₂.hom ≫ φ₂ = r₂ ≫ p₂.hom := by
  obtain ⟨ε, hε⟩ := hε
  refine ⟨c.symm ≪≫ G.mapIso e₁ ≪≫ asIso b ≪≫ R.mapIso (asIso t) ≪≫ ε, ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, Category.assoc]
  rw [hε, ← Category.assoc (R.map t), ← Category.assoc b, ← hbc, ← Category.assoc (G.map e₁.hom),
    ← G.map_comp, h₁, G.map_comp, Category.assoc, hd, ← Category.assoc (G.map r₁), ← hc,
    Category.assoc c.hom, Iso.inv_hom_id_assoc]

end HodgeAtoms
