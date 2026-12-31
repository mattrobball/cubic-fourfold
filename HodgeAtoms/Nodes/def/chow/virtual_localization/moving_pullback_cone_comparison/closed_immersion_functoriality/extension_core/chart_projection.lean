module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.local_projection_change
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_square_iso
public section
open HomologicalComplex CochainComplex DerivedCategory
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory

/-- The comparison on the chart gives the prescribed source and target on
single complexes, with the conormal identification removed on the quotient. -/
theorem coneSpecialization_chartProjection
    {R W Z : StackInGroupoids.{0}} (hR : IsDeligneMumford R) (hW : IsDeligneMumford W)
    (hZ : IsAlgebraicStack Z)
    {f : R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {u : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {w : W.toSchPseudofunctor ⟶ R.toSchPseudofunctor}
    (P : RelativeDmCotangentPresentation f) (B E : RelativeDmCotangentPresentation u)
    (I₀ : RelativeDmCotangentPresentation w)
    {X₀ Y₀ : CochainComplex (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor))) ℤ}
    (l₀ : X₀ ⟶ Y₀) (x₀ : Q.obj X₀ ≅ (dmStackDerivedPullback w hR hW).obj (P.cotangentObject hR hZ))
    (y₀ : Q.obj Y₀ ≅ B.cotangentObject hW hZ)
    (π₀ : Q.obj (mappingCone l₀) ⟶ I₀.cotangentObject hW hR.isAlgebraicStack)
    {CW : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor))}
    (bc : I₀.cotangentObject hW hR.isAlgebraicStack ⟶ (DerivedCategory.singleFunctor _ (-1)).obj CW)
    {U M : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {j : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hS : IsAlgebraicStack (schemeStack S))
    (h : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p) (D : RelativeDmCotangentPresentation j)
    (I : RelativeDmCotangentPresentation h)
    (A' : RelativeDmCotangentPresentation p) (D' : RelativeDmCotangentPresentation j)
    (I' : RelativeDmCotangentPresentation h)
    (g : M.toSchPseudofunctor ⟶ R.toSchPseudofunctor)
    (r : U.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (k : (schemeStack S).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (eg : g ≫ f ≅ p ≫ k) (er : r ≫ u ≅ j ≫ k) (rx : r ≫ w ≅ h ≫ g)
    {L : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))} {J N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))}
    (ca : (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hM hS) ≅
      ((DerivedCategory.singleFunctor _ 0).obj L)⟦(1 : ℤ)⟧)
    (cd : (DerivedCategory.TStructure.t.truncGE (-1)).obj (D.cotangentObject hU hS) ≅
      ((DerivedCategory.singleFunctor _ 0).obj J)⟦(1 : ℤ)⟧)
    (ci : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hM.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    (e : h ≫ p ≅ j)
    (i : (modulePullback _ _ (inducedEtaleRingedToposMorphism h hM hU)).obj L ⟶ J)
    (b : (modulePullback _ _ (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU)).obj J ⟶ N)
    (q : J ⟶ (modulePullback _ _ (inducedEtaleRingedToposMorphism r hW hU)).obj CW)
    (μ : (modulePullback _ _ (inducedEtaleRingedToposMorphism r hW hU)).obj CW ⟶ N) [IsIso μ]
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
    let ηI := inducedEtaleRingedToposMorphism w hR hW
    let ηJ := inducedEtaleRingedToposMorphism h hM hU
    let ηG := inducedEtaleRingedToposMorphism g hR hM
    let ηH := inducedEtaleRingedToposMorphism r hW hU
    let top := (ringedToposIsoSymm (etaleRingedToposCompositionIso w r hR hW hU)).trans
      ((etaleRingedToposTwoCellIso (f := r ≫ w) (g := h ≫ g) hR hU rx).trans
        (etaleRingedToposCompositionIso g h hR hM hU))
    let θ := ringedToposDerivedPullbackSquareIso ηI ηJ ηG ηH top
    let F := modulePullback.{1} _ _ ηH
    let G := dmStackDerivedPullback r hW hU
    let H := dmStackDerivedPullback h hM hU
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηH).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηJ).choose
    let F' := F.mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (ι : Q ⋙ G ≅ F' ⋙ Q), ι.hom = ringedToposPullbackCochainComparison _ _ ηH →
    let Q₂ : CochainComplex (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ℤ ⥤
      DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) := Q
    let e₂ : G.obj (Q.obj (mappingCone l₀)) ≅ Q₂.obj (mappingCone (F'.map l₀)) := ι.app (mappingCone l₀) ≪≫ Q₂.mapIso (mappingCone.mapHomologicalComplexIso l₀ F)
    let z₂ := G.mapIso ((singleFunctorIsoCompQ _ (-1)).app CW) ≪≫
      ι.app ((CochainComplex.singleFunctor _ (-1)).obj CW) ≪≫
      Q₂.mapIso ((singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).app CW)
    let T := CochainComplex.singleFunctor (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)
    let t := (singleFunctorIsoCompQ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) (-1)).hom
    (RelativeDmCotangentDescent hW hU hR.isAlgebraicStack hM.isAlgebraicStack w h r g rx I₀ I).val ≫
      conormalTruncationMap ci = G.map bc ≫ ringedToposSinglePullbackComparison ηH (-1) CW ≫
        (DerivedCategory.singleFunctor _ (-1)).map μ →
    (∃ c, CoherentConeMap (F'.map l₀) l
      ((ι.app X₀).inv ≫ G.map x₀.hom ≫ (θ.inv.app (P.cotangentObject hR hZ) ≫
       H.map (RelativeDmCotangentDescent hR hM hZ hS f p g k eg P A').val) ≫ x.inv)
      ((ι.app Y₀).inv ≫ G.map y₀.hom ≫
       (RelativeDmCotangentDescent hW hU hZ hS u j r k er B D').val ≫ y.inv) c ∧
      c ≫ π = Q.map (mappingCone.mapHomologicalComplexIso l₀ F).inv ≫ (ι.app (mappingCone l₀)).inv ≫ G.map π₀ ≫
        (RelativeDmCotangentDescent hW hU hR.isAlgebraicStack hM.isAlgebraicStack w h r g rx I₀ I').val) →
    let δ₁ := (RelativeDmCotangentDescent hR hM hZ hS f p g k eg P A).val ≫ conormalTruncationMap ca
    let δ₂ := (RelativeDmCotangentDescent hW hU hZ hS u j r k er E D).val ≫ conormalTruncationMap cd
    let a₂ := (ι.app X₀).inv ≫ G.map x₀.hom ≫ (dmDerivedPullbackCompIso w r hR hW hU).inv.app (P.cotangentObject hR hZ) ≫
      (dmEtaleDerivedTwoMorphism hR hU rx).hom.app (P.cotangentObject hR hZ) ≫
      (dmDerivedPullbackCompIso g h hR hM hU).hom.app (P.cotangentObject hR hZ) ≫ H.map δ₁ ≫
      derivedSingleCochainComparison (modulePullback.{1} _ _ ηJ) H (ringedToposPullbackCochainComparison.{1} _ _ ηJ) (-1) L ≫ t.app _
    let b₂ := (ι.app Y₀).inv ≫ G.map (y₀ ≪≫ dmCotangentIdentitySquareIso hW hZ u B E).hom ≫ δ₂ ≫ t.app J
    ∀ (wq : T.map i ≫ T.map q = 0), ∃ c₂, CoherentConeMap (F'.map l₀) (T.map i) a₂ b₂ c₂ ∧
      c₂ ≫ Q.map (mappingCone.descShortComplex (ShortComplex.mk (T.map i) (T.map q) wq)) =
        e₂.inv ≫ G.map (π₀ ≫ bc) ≫ z₂.hom := by
  intro ηI ηJ ηG ηH top θ F G H F' ι hι Q₂ e₂ z₂ T t hμ hcone δ₁ δ₂ a₂ b₂ wq
  obtain ⟨c,hc,hπ⟩ := hcone
  obtain ⟨d,hd,hp⟩ := coneSpecialization_localProjectionChange hU hM hS h A D I A' D' I'
    ca cd ci e i b q μ hi hb hq l x y π hl hr wq
  refine ⟨c ≫ d, ?_, ?_⟩
  · have hh := hc.comp hd
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at hh
    have hs := coneSpecialization_chartSquareIso hR hW hM hU w h g r rx (P.cotangentObject hR hZ)
    have ha := relativeDmCotangentDescent_comp_identitySquareIso hR hM hZ hS f p g k eg P A' A
    have hb₀ := relativeDmCotangentDescent_comp_identitySquareIso hW hU hZ hS u j r k er B D' D
    have hb₁ := dmStackDerivedPullback_map_identitySquareIso_comp hW hU hZ hS u j r k er B E D
    have ht := ringedToposSinglePullbackComparison_eq_comp _ _ ηJ (-1) L
    erw [Category.assoc (θ.inv.app _), hs, ← Functor.map_comp_assoc H, ← Category.assoc _ (dmCotangentIdentitySquareIso hM hS p A' A).hom, ha,
      ← Category.assoc _ (dmCotangentIdentitySquareIso hU hS j D' D).hom, hb₀, ht] at hh
    unfold a₂ b₂ δ₁ δ₂
    erw [Iso.trans_hom, G.map_comp, derivedSingleCochainComparison_eq_public]
    simp only [Category.assoc] at hh ⊢
    erw [← Category.assoc _ (RelativeDmCotangentDescent hW hU hZ hS u j r k er E D).val, hb₁]
    erw [Category.assoc ((dmDerivedPullbackCompIso w r hR hW hU).inv.app (P.cotangentObject hR hZ)),
      Category.assoc ((dmEtaleDerivedTwoMorphism hR hU rx).hom.app (P.cotangentObject hR hZ)),
      Category.assoc ((ringedToposPullbackCochainComparison.{1} _ _ ηJ).app ((CochainComplex.singleFunctor _ (-1)).obj L))] at hh
    exact hh
  · rw [Category.assoc, hp, ← Category.assoc, hπ]
    have hi₀ := relativeDmCotangentDescent_comp_identitySquareIso hW hU hR.isAlgebraicStack
      hM.isAlgebraicStack w h r g rx I₀ I' I
    have hz : ringedToposSinglePullbackComparison ηH (-1) CW ≫ t.app (F.obj CW) = z₂.hom := by
      unfold z₂
      erw [ringedToposSinglePullbackComparison_eq_comp _ _ ηH (-1) CW, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
        Functor.mapIso_hom, Iso.app_hom, ← hι]
      have hz₀ : G.map ((singleFunctorIsoCompQ _ (-1)).hom.app CW) = 𝟙 _ := G.map_id _
      erw [Iso.app_hom, hz₀, Category.id_comp]
      exact Category.comp_id _
    simp only [Category.assoc]
    erw [← Category.assoc _ (dmCotangentIdentitySquareIso hU hM.isAlgebraicStack h I' I).hom, hi₀,
      ← Category.assoc _ (conormalTruncationMap ci), hμ]
    erw [Category.assoc (G.map bc), Category.assoc (ringedToposSinglePullbackComparison ηH (-1) CW), ← Functor.map_comp_assoc _ μ (inv μ), IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [hz]
    simp only [e₂, Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
    rfl
end HodgeAtoms
