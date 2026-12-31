module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.cotangentMap_isIso_of_inverseImage
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_base
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Identify the source of the composition chain map with derived pullback, with the explicit comparison for further changes of site. -/
theorem coneSpecialization_compositionIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism R S) (φ : A ⟶ R)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage p.geometric).obj R)))] :
    let B := (ringedInverseImage p.geometric).obj R
    let f : RingedToposMorphism R B := ⟨p.geometric, 𝟙 B⟩
    let g := ringedToposMorphismOfRingMap p.structureMap
    let e := ringedToposFactorizationIso p
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose_spec.2
    let α := (ringedInverseImage p.geometric).map φ
    let L := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)
    ∃ i : (ringedToposTotalLeftPullback R S p).obj L ≅
        DerivedCategory.Q.obj (((modulePullback B S g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)),
      i.hom = (totalPullbackTwoMorphismComparison e).inv.app L ≫
        (totalPullbackCompositionComparison f g).hom.app L ≫
        (ringedToposTotalLeftPullback B S g).map
          (ringedToposCotangentMap φ α f (𝟙 _) (by change α ≫ 𝟙 _ = 𝟙 _ ≫ α; simp)) ≫
        (ringedToposPullbackCochainComparison B S g).app (cotangentCochainComplexOfSheafMap α) ∧
      ∀ {A' : Sheaf K CommRingCat.{w}} (s : A' ⟶ S)
        (k : (ringedInverseImage p.geometric).obj A ≅ A') (h : k.hom ≫ s = α ≫ p.structureMap),
        i.hom ≫ DerivedCategory.Q.map (ringedCotangentCompositionChainMap α p.structureMap) ≫
          (cotangentTowerBaseChangeIso (α ≫ p.structureMap) s k h).hom =
          ringedToposCotangentMap φ s p k.hom h.symm := by
  intro B f g e α L
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose_spec.2
  have hf : (ringedInverseImage f.geometric).map φ ≫ f.structureMap = 𝟙 _ ≫ α := by
    change α ≫ 𝟙 _ = 𝟙 _ ≫ α
    simp
  have : IsIso f.structureMap := show IsIso (𝟙 B) by infer_instance
  have := cotangentMap_isIso_of_inverseImage φ α f (𝟙 _) hf
  have := isIso_pullbackCochainComparison_cotangent α g
  let i := ((totalPullbackTwoMorphismComparison e).app L).symm ≪≫
    (totalPullbackCompositionComparison f g).app L ≪≫
    (ringedToposTotalLeftPullback B S g).mapIso (asIso (ringedToposCotangentMap φ α f (𝟙 _) hf)) ≪≫
    asIso ((ringedToposPullbackCochainComparison B S g).app (cotangentCochainComplexOfSheafMap α))
  refine ⟨i,rfl,?_⟩
  intro A' s k h
  rw [← Category.assoc, ← towerCotangentMap_baseIso φ p s k h,
    chartFactor_cotangent p φ (Category.id_comp _).symm]
  dsimp only [i,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,asIso_hom]
  simp only [Category.assoc]
  rfl
end HodgeAtoms.Stack
