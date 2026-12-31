module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

/-- Taking the right mate across the two adjunctions in a square whose vertical maps are
equivalences preserves invertibility. -/
@[blueprint "mate_isomorphism_under_equivalence_square"]
theorem mate_isIso_of_equivalence_square
    {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    {G : C ⥤ E} {G' : E ⥤ C} {H : D ⥤ F} {H' : F ⥤ D}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : G ⊣ G') (adjH : H ⊣ H')
    (hGu : ∀ A, IsIso (adjG.unit.app A)) (hGε : ∀ A, IsIso (adjG.counit.app A))
    (hHu : ∀ A, IsIso (adjH.unit.app A)) (hHε : ∀ A, IsIso (adjH.counit.app A))
    (θ : L₁ ⋙ H ≅ G ⋙ L₂) :
    ∀ A, IsIso ((mateEquiv adj₁ adj₂ θ.inv).app A) := by
  intro A
  have _ : IsIso adjG.unit := NatIso.isIso_of_isIso_app _
  have _ : IsIso adjG.counit := NatIso.isIso_of_isIso_app _
  have _ : IsIso adjH.unit := NatIso.isIso_of_isIso_app _
  have _ : IsIso adjH.counit := NatIso.isIso_of_isIso_app _
  let eG : C ≌ E := adjG.toEquivalence
  have hcomp : IsIso (mateEquiv adjH adjG (mateEquiv adj₁ adj₂ θ.inv)) := by
    rw [iterated_mateEquiv_conjugateEquiv]
    infer_instance
  let β := mateEquiv adj₁ adj₂ θ.inv
  have happ : IsIso ((mateEquiv adjH adjG β).app (H.obj A)) := inferInstance
  have _ : IsIso (adjG.unit.app (R₁.obj (H'.obj (H.obj A)))) := hGu _
  have _ : IsIso (adjH.counit.app (H.obj A)) := hHε _
  have _ : IsIso (adjH.unit.app A) := hHu _
  have hG' : IsIso (eG.inverse.map (β.app (H'.obj (H.obj A)))) := by
    simp only [mateEquiv_apply, NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
      Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
      Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp] at happ
    have h1 : IsIso (G'.map (β.app (H'.obj (H.obj A))) ≫
        G'.map (R₂.map (adjH.counit.app (H.obj A)))) :=
      IsIso.of_isIso_comp_left (adjG.unit.app (R₁.obj (H'.obj (H.obj A)))) _
    have h2 : IsIso (R₂.map (adjH.counit.app (H.obj A))) := inferInstance
    have h3 : IsIso (G'.map (R₂.map (adjH.counit.app (H.obj A)))) := inferInstance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h3 h1
  have hβH' : IsIso (β.app (H'.obj (H.obj A))) :=
    isIso_of_reflects_iso (β.app (H'.obj (H.obj A))) eG.inverse
  have hnat : (R₁ ⋙ G).map (adjH.unit.app A) ≫ β.app (H'.obj (H.obj A)) =
      β.app A ≫ (H ⋙ R₂).map (adjH.unit.app A) := β.naturality (adjH.unit.app A)
  have h1 : IsIso (β.app A ≫ (H ⋙ R₂).map (adjH.unit.app A)) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right (β.app A) ((H ⋙ R₂).map (adjH.unit.app A))

end HodgeAtoms.SchemeEtaleZariski
