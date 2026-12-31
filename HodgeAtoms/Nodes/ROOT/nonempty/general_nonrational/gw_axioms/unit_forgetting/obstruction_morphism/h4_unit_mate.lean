module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- An invertible mate at the pulled-back coefficient lets one test the
adjunction unit after change of base. -/
theorem isIso_map_unit_of_mate
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {G : C ⥤ E} {H : D ⥤ F}
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (sq : G ⋙ L₂ ≅ L₁ ⋙ H) (X : C)
    (hbc : IsIso ((mateEquiv adj₁ adj₂ sq.hom).app (L₁.obj X)))
    (h : IsIso (adj₂.unit.app (G.obj X))) :
    IsIso (G.map (adj₁.unit.app X)) := by
  have hc : IsIso (G.map (adj₁.unit.app X) ≫
      (mateEquiv adj₁ adj₂ sq.hom).app (L₁.obj X)) := by
    rw [unit_mateEquiv]
    change IsIso (adj₂.unit.app (G.obj X) ≫ R₂.map (sq.hom.app X))
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((mateEquiv adj₁ adj₂ sq.hom).app (L₁.obj X))

end HodgeAtoms.Stack
