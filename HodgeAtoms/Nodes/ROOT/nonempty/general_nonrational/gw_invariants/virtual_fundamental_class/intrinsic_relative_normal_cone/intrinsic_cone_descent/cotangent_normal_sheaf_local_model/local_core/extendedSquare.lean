module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.factorDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.factorPaste.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.geomTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.twoPastes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.squareBasePre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_pasted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f.geometric).obj R)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f'.geometric).obj R')))]
open CategoryTheory.Sheaf.RingedToposMorphism
set_option backward.isDefEq.respectTransparency false in
omit
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))] in
/-- Pure inverse image comparison on cotangent complexes under a change of square. -/
theorem geometricCotangent_square
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf J' CommRingCat.{w}}
    (φ : A ⟶ R) (φ' : A' ⟶ R') (c : (ringedInverseImage h.geometric).obj A ⟶ A')
    (hc : (ringedInverseImage h.geometric).map φ ≫ h.structureMap = c ≫ φ') :
    let B := (ringedInverseImage f.geometric).obj R
    let B' := (ringedInverseImage f'.geometric).obj R'
    let a : RingedToposMorphism R B := ⟨f.geometric, 𝟙 B⟩
    let a' : RingedToposMorphism R' B' := ⟨f'.geometric, 𝟙 B'⟩
    let b := (RingedToposMorphism.squareBaseRingMap f f' h g e).1
    let v : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let α := (ringedInverseImage f.geometric).map φ
    let α' := (ringedInverseImage f'.geometric).map φ'
    let d := (inverseImageCompositionComparison f.geometric g.geometric).inv.app A ≫
      (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison h.geometric f'.geometric).hom.app A ≫
      (ringedInverseImage f'.geometric).map c
    ∀ (s : RingedToposMorphism.Iso (a.comp v) (h.comp a')),
    s.toGeometricIso = e.toGeometricIso →
    ∀ (hd : (ringedInverseImage v.geometric).map α ≫ v.structureMap = d ≫ α'),
    let u := ringedToposCotangentMap φ α a (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    let u' := ringedToposCotangentMap φ' α' a' (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (ringedToposTotalLeftPullback B B' v).map u ≫ ringedToposCotangentMap α α' v d hd =
      (ringedToposDerivedPullbackSquareIso a a' h v s).inv.app
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ)) ≫
      (ringedToposTotalLeftPullback R' B' a').map (ringedToposCotangentMap φ φ' h c hc) ≫ u' := by
  intro B B' a a' b v α α' d s hs hd u u'
  · refine ringedToposCotangentMap_pullbackSquare s (a := 𝟙 _) (d := 𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) hd hc (by rw [Category.comp_id, Category.id_comp]) ?_
    rw [hs, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from derived pullback to the extended cotangent complex is
natural for a square of ringed topoi and a compatible map of coefficient rings. -/
theorem extendedCotangent_square
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf J' CommRingCat.{w}}
    (φ : A ⟶ R) (φ' : A' ⟶ R') (c : (ringedInverseImage h.geometric).obj A ⟶ A')
    (hc : (ringedInverseImage h.geometric).map φ ≫ h.structureMap = c ≫ φ') :
    let B := (ringedInverseImage f.geometric).obj R
    let B' := (ringedInverseImage f'.geometric).obj R'
    let a : RingedToposMorphism R B := ⟨f.geometric, 𝟙 B⟩
    let a' : RingedToposMorphism R' B' := ⟨f'.geometric, 𝟙 B'⟩
    let i := ringedToposMorphismOfRingMap f.structureMap
    let i' := ringedToposMorphismOfRingMap f'.structureMap
    let b := (RingedToposMorphism.squareBaseRingMap f f' h g e).1
    let v : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B S' := ⟨g.geometric, b ≫ f'.structureMap⟩
    let α := (ringedInverseImage f.geometric).map φ
    let α' := (ringedInverseImage f'.geometric).map φ'
    let d := (inverseImageCompositionComparison f.geometric g.geometric).inv.app A ≫
      (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison h.geometric f'.geometric).hom.app A ≫
      (ringedInverseImage f'.geometric).map c
    ∀ (hd : (ringedInverseImage v.geometric).map α ≫ v.structureMap = d ≫ α')
      (σ : RingedToposMorphism.Iso p (i.comp g)) (ρ : RingedToposMorphism.Iso p (v.comp i')),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm →
    ρ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm →
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i').choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ v).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (i.comp g)).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (v.comp i')).choose
    let X := cotangentCochainComplexOfSheafMap.{w} α
    let X' := cotangentCochainComplexOfSheafMap.{w} α'
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso ρ).trans (modulePullbackCompIso v i')).symm (ComplexShape.up ℤ)
    let W := (modulePullback B' S' i').mapHomologicalComplex (ComplexShape.up ℤ)
    let z := (ringedToposPullbackCochainComparison S S' g).app
        (((modulePullback B S i).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
      DerivedCategory.Q.map (r.hom.app X ≫ t.inv.app X ≫
        W.map (cotangentTransferComplexMap α α' v d hd))
    let m := ringedToposPastedPullbackComp a i f (ringedToposIsoSymm (ringedToposFactorizationIso f))
    let m' := ringedToposPastedPullbackComp a' i' f' (ringedToposIsoSymm (ringedToposFactorizationIso f'))
    let L := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ)
    let L' := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ')
    let u := ringedToposCotangentMap φ α a (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    let u' := ringedToposCotangentMap φ' α' a' (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (ringedToposTotalLeftPullback S S' g).map (m.inv.app L ≫
        (ringedToposTotalLeftPullback B S i).map u ≫ (ringedToposPullbackCochainComparison B S i).app X) ≫ z =
      (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app L ≫
      (ringedToposTotalLeftPullback R' S' f').map (ringedToposCotangentMap φ φ' h c hc) ≫
      m'.inv.app L' ≫ (ringedToposTotalLeftPullback B' S' i').map u' ≫
        (ringedToposPullbackCochainComparison B' S' i').app X' := by
  intro B B' a a' i i' b v p α α' d hd σ ρ hσ hρ
  refine (ringedToposFactorization_paste f f' h g e σ ρ hσ hρ).elim fun s H => ?_
  refine H.elim fun t ht => ?_
  intro ai aj ag av ap aig avi X X' r t' W z m m' L L' u u'
  have hu := cochainSquare_two_pastes (p := p) (p₁ := i) (p₂ := g) (p₃ := v) (p₄ := i')
    σ ρ t ht.2.1 X (Y := X') (cotangentTransferComplexMap α α' v d hd)
  have hg := geometricCotangent_square f f' h g e φ φ' c hc s ht.1 hd
  rw [ringedToposCotangentMap_eq_transferMap α α' v d hd] at hg
  exact ringedToposFactorization_compare f f' h g e s t ht.2.2 u u'
    ((ringedToposPullbackCochainComparison B S i).app X)
    ((ringedToposPullbackCochainComparison B' S' i').app X')
    (ringedToposCotangentMap φ φ' h c hc)
    _ z hg hu
end HodgeAtoms.Stack.CotangentLocal
