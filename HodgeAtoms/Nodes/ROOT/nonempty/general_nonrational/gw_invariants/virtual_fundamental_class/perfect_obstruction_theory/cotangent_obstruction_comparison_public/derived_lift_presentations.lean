module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

public section

open CategoryTheory CategoryTheory.Functor

namespace HodgeAtoms.Stack

/-- Lift a comparison specified on a category of presentations through a
left derived functor, after postcomposing with an arbitrary functor. -/
@[blueprint "HodgeAtoms.Stack.leftDerivedLift_on_presentations"]
theorem leftDerivedLift_on_presentations
    {C₀ C D H E P : Type*} [Category* C₀] [Category* C] [Category* D]
    [Category* H] [Category* E] [Category* P]
    {W₀ : MorphismProperty C₀} {W : MorphismProperty C}
    {Φ : LocalizerMorphism W₀ W} [Φ.IsLeftDerivabilityStructure]
    {F : C ⥤ H} (hF : Φ.Derives F)
    {Q : C ⥤ D} [Q.IsLocalization W] {L : D ⥤ H}
    (α : Q ⋙ L ⟶ F) [L.IsLeftDerivedFunctor α W]
    (q : P ⥤ C) [((whiskeringLeft P C E).obj q).Full]
    {R : P ⥤ D} (i : q ⋙ Q ≅ R)
    {T : P ⥤ H} (j : q ⋙ F ≅ T)
    (U : H ⥤ E) (A : D ⥤ E) (β : R ⋙ A ⟶ T ⋙ U) :
    ∃ θ : A ⟶ L ⋙ U, ∀ X, θ.app (R.obj X) ≫
      U.map (L.map (i.inv.app X) ≫ α.app (q.obj X) ≫ j.hom.app X) = β.app X := by
  let V := (whiskeringLeft P C E).obj q
  let γ : V.obj (Q ⋙ A) ⟶ V.obj (F ⋙ U) :=
    (associator q Q A).inv ≫ whiskerRight i.hom A ≫ β ≫
      whiskerRight j.inv U ≫ (associator q F U).hom
  let δ : Q ⋙ A ⟶ F ⋙ U := V.preimage γ
  have hδ (X : P) : δ.app (q.obj X) =
      A.map (i.hom.app X) ≫ β.app X ≫ U.map (j.inv.app X) := by
    have h := NatTrans.congr_app (V.map_preimage γ) X
    change δ.app (q.obj X) = 𝟙 _ ≫ A.map (i.hom.app X) ≫ β.app X ≫
      U.map (j.inv.app X) ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h
  let η := (associator Q L U).inv ≫ whiskerRight α U
  have : (L ⋙ U).IsLeftDerivedFunctor η W := hF.isLeftDerivedFunctor_comp α U
  let θ := (L ⋙ U).leftDerivedLift η W A δ
  refine ⟨θ, fun X => ?_⟩
  have hθ : θ.app (Q.obj (q.obj X)) ≫ U.map (α.app (q.obj X)) = δ.app (q.obj X) := by
    have h := (L ⋙ U).leftDerived_fac_app η W A δ (q.obj X)
    change θ.app (Q.obj (q.obj X)) ≫ 𝟙 _ ≫ U.map (α.app (q.obj X)) = _ at h
    rwa [Category.id_comp] at h
  have hn : θ.app (R.obj X) ≫ U.map (L.map (i.inv.app X)) =
      A.map (i.inv.app X) ≫ θ.app (Q.obj (q.obj X)) := (θ.naturality (i.inv.app X)).symm
  rw [U.map_comp, U.map_comp, ← Category.assoc, hn,
    Category.assoc, ← Category.assoc (θ.app _), hθ, hδ, Category.assoc (A.map (i.hom.app X)), ← Category.assoc,
    ← A.map_comp, i.inv_hom_id_app, A.map_id, Category.id_comp, Category.assoc,
    ← U.map_comp, j.inv_hom_id_app, U.map_id]
  exact Category.comp_id _

end HodgeAtoms.Stack
