module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.local_projection
public section
open CochainComplex DerivedCategory
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory

/-- Transport the model to the three chosen chart presentations before projection. -/
theorem coneSpecialization_localProjectionChange {U M : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {j : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hS : IsAlgebraicStack (schemeStack S))
    (h : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p) (D : RelativeDmCotangentPresentation j)
    (I : RelativeDmCotangentPresentation h)
    (A' : RelativeDmCotangentPresentation p) (D' : RelativeDmCotangentPresentation j)
    (I' : RelativeDmCotangentPresentation h)
    {L : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))} {J K N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))}
    (ca : (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hM hS) ≅
      ((DerivedCategory.singleFunctor _ 0).obj L)⟦(1 : ℤ)⟧)
    (cd : (DerivedCategory.TStructure.t.truncGE (-1)).obj (D.cotangentObject hU hS) ≅
      ((DerivedCategory.singleFunctor _ 0).obj J)⟦(1 : ℤ)⟧)
    (ci : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hM.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    (e : h ≫ p ≅ j)
    (i : (modulePullback _ _ (inducedEtaleRingedToposMorphism h hM hU)).obj L ⟶ J)
    (b : (modulePullback _ _ (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU)).obj J ⟶ N)
    (q : J ⟶ K) (μ : K ⟶ N) [IsIso μ]
    (hi : (RelativeDmCotangentDescent hM hU hS hS p j h (𝟙 _) (e ≪≫ (ρ_ j).symm) A D).val ≫ conormalTruncationMap cd =
      (dmStackDerivedPullback h hM hU).map (conormalTruncationMap ca) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L ≫
      (DerivedCategory.singleFunctor _ (-1)).map i)
    (hb : (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h (𝟙 _) p (λ_ j ≪≫ e.symm) D I).val ≫
      conormalTruncationMap ci = (dmStackDerivedPullback (𝟙 U.toSchPseudofunctor) hU hU).map (conormalTruncationMap cd) ≫
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU) (-1) J ≫
      (DerivedCategory.singleFunctor _ (-1)).map b)
    (hq : q ≫ μ =
      (modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso U hU) ≪≫
       modulePullbackIdIso (structureSheafCommRing U.toSchPseudofunctor)).inv.app J ≫ b)

    {X Y : CochainComplex (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ℤ} (l : X ⟶ Y) [(Q.obj X).IsLE (-1)]
    (x : Q.obj X ≅ (dmStackDerivedPullback h hM hU).obj (A'.cotangentObject hM hS))
    (y : Q.obj Y ≅ D'.cotangentObject hU hS)
    (π : Q.obj (mappingCone l) ⟶ I'.cotangentObject hU hM.isAlgebraicStack)
    (hl : Q.map l ≫ y.hom = x.hom ≫
      (RelativeDmCotangentDescent hM hU hS hS p j h (𝟙 _) (e ≪≫ (ρ_ j).symm) A' D').val)
    (hr : Q.map (mappingCone.inr l) ≫ π = y.hom ≫
      (dmDerivedPullbackIdentityIso U hU).inv.app (D'.cotangentObject hU hS) ≫
      (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h (𝟙 _) p
        (λ_ j ≪≫ e.symm) D' I').val) :
    let a := dmCotangentIdentitySquareIso hM hS p A' A
    let d := dmCotangentIdentitySquareIso hU hS j D' D
    let r := dmCotangentIdentitySquareIso hU hM.isAlgebraicStack h I' I
    let T := CochainComplex.singleFunctor (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)
    let t := (singleFunctorIsoCompQ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)).hom
    ∀ (w : T.map i ≫ T.map q = 0), ∃ c, CoherentConeMap l (T.map i)
      (x.hom ≫ (dmStackDerivedPullback h hM hU).map (a.hom ≫ conormalTruncationMap ca) ≫
        ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism h hM hU) (-1) L ≫
        t.app _) (y.hom ≫ d.hom ≫ conormalTruncationMap cd ≫ t.app J) c ∧
      c ≫ Q.map (mappingCone.descShortComplex (ShortComplex.mk (T.map i) (T.map q) w)) =
        π ≫ r.hom ≫ conormalTruncationMap ci ≫ (DerivedCategory.singleFunctor _ (-1)).map (inv μ) ≫
          t.app K := by
  intro a d r T t w
  let F := dmStackDerivedPullback h hM hU
  let e₀ := e ≪≫ (ρ_ j).symm
  let e₁ := λ_ j ≪≫ e.symm
  have he : λ_ j ≪≫ (ρ_ j).symm ≪≫ e₀.symm = e₁ := by
    simp [e₀,e₁]
  have hl₀ : Q.map l ≫ (y.hom ≫ d.hom) = (x.hom ≫ F.map a.hom) ≫
      (RelativeDmCotangentDescent hM hU hS hS p j h (𝟙 _) e₀ A D).val := by
    rw [← Category.assoc, hl, Category.assoc, Category.assoc]
    erw [relativeDmCotangentDescent_comp_identitySquareIso hM hU hS hS p j h (𝟙 _) e₀ A' D' D,
      dmStackDerivedPullback_map_identitySquareIso_comp hM hU hS hS p j h (𝟙 _) e₀ A' A D]
  have hr₀ : Q.map (mappingCone.inr l) ≫ π ≫ r.hom = (y.hom ≫ d.hom) ≫
      (dmDerivedPullbackIdentityIso U hU).inv.app (D.cotangentObject hU hS) ≫
      (RelativeDmCotangentDescent hU hU hS hM.isAlgebraicStack j h (𝟙 _) p
        (λ_ j ≪≫ (ρ_ j).symm ≪≫ e₀.symm) D I).val := by
    rw [he, ← Category.assoc, hr, Category.assoc, Category.assoc, Category.assoc]
    have nat := (dmDerivedPullbackIdentityIso U hU).inv.naturality d.hom
    dsimp only [Functor.id_map] at nat
    erw [relativeDmCotangentDescent_comp_identitySquareIso hU hU hS hM.isAlgebraicStack j h (𝟙 _) p e₁ D' I' I,
      ← Category.assoc d.hom, nat,
      Category.assoc, dmStackDerivedPullback_map_identitySquareIso_comp hU hU hS hM.isAlgebraicStack j h (𝟙 _) p e₁ D' D I]
  obtain ⟨c,hc,hp⟩ := coneSpecialization_localProjection hU hM hS h A D I ca cd ci e₀ i b q μ hi
    (by rw [he]; exact hb) hq l (x ≪≫ F.mapIso a) (y ≪≫ d) (π ≫ r.hom) hl₀ hr₀ w
  refine ⟨c, ?_, ?_⟩
  · simpa only [Iso.trans_hom, Functor.mapIso_hom, F, Functor.map_comp, Category.assoc] using hc
  · exact hp.trans (Category.assoc _ _ _)
end HodgeAtoms
