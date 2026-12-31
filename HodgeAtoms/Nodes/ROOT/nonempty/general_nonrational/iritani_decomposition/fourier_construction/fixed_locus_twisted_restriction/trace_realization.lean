module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- A specified realization of the first arrow transports along base
change by the composite of the given three comparison maps. -/
theorem bigJFixed_trace_realization
    {C C' D : Type*} [Category C] [Category C'] [Category D] (G : C ⥤ C') (R : D ⥤ C')
    {Q₁ E₁ K₁ : C} {Q₂ P₂ E₂ K₂ : C'} {A A' : D}
    (r₁ : Q₁ ⟶ K₁) (r₂ : Q₂ ⟶ P₂) (e₁ : Q₁ ≅ E₁) (e₂ : Q₂ ≅ E₂)
    (p₂ : P₂ ≅ K₂) (φ₁ : E₁ ⟶ K₁) (φ₂ : E₂ ⟶ K₂)
    (h₁ : e₁.hom ≫ φ₁ = r₁) (h₂ : e₂.hom ≫ φ₂ = r₂ ≫ p₂.hom)
    (b : G.obj E₁ ⟶ R.obj A) (t : A ⟶ A') (hb : IsIso b) (ht : IsIso t)
    (φ' : R.obj A' ⟶ G.obj K₁) (hbc : G.map φ₁ = b ≫ R.map t ≫ φ')
    {B : D} (a : R.obj B ⟶ E₂)
    (m : G.obj K₁ ⟶ K₂) (s : A' ⟶ B) (hs : IsIso s)
    (hε : R.map s ≫ a ≫ φ₂ = φ' ≫ m)
    (d : G.obj K₁ ⟶ P₂) (hd : m = d ≫ p₂.hom) :
    ∃ (i : G.obj Q₁ ≅ R.obj B) (j : Q₂ ≅ E₂),
      i.hom = G.map e₁.hom ≫ b ≫ R.map t ≫ R.map s ∧
      G.map r₁ ≫ d = i.hom ≫ a ≫ j.inv ≫ r₂ := by
  refine ⟨G.mapIso e₁ ≪≫ asIso b ≪≫ R.mapIso (asIso t) ≪≫ R.mapIso (asIso s), e₂, rfl, ?_⟩
  rw [← cancel_mono p₂.hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  rw [← h₂, Iso.inv_hom_id_assoc, hε, ← hd, ← h₁, G.map_comp, hbc]
  simp only [Category.assoc]

end HodgeAtoms.Stack
