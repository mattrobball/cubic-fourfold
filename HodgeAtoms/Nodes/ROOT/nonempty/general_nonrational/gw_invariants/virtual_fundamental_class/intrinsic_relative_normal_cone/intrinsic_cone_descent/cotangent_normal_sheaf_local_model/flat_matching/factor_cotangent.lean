module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_base.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_cochain.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_pasted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

/-- Factor the ambient cotangent map through the cochain extension
along the structural ring map of a morphism of ringed topoi. -/
theorem chartFactor_cotangent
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
    ∀ h : (ringedInverseImage p.geometric).map φ ≫ p.structureMap = 𝟙 _ ≫ (α ≫ p.structureMap),
    ringedToposCotangentMap φ (α ≫ p.structureMap) p (𝟙 _) h =
      (totalPullbackTwoMorphismComparison e).inv.app L ≫
      (totalPullbackCompositionComparison f g).hom.app L ≫
      (ringedToposTotalLeftPullback B S g).map
        (ringedToposCotangentMap φ α f (𝟙 _) (by change α ≫ 𝟙 _ = 𝟙 _ ≫ α; rw [Category.comp_id, Category.id_comp])) ≫
      (ringedToposPullbackCochainComparison B S g).app (cotangentCochainComplexOfSheafMap α) ≫
        DerivedCategory.Q.map (ringedCotangentCompositionChainMap α p.structureMap) := by
  intro B f g e α L h
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose_spec.2
  obtain ⟨hg, hv⟩ := chartFactor_cochain α p.structureMap
  have hf : (ringedInverseImage f.geometric).map φ ≫ f.structureMap = 𝟙 _ ≫ α := by
    change α ≫ 𝟙 _ = 𝟙 _ ≫ α
    rw [Category.comp_id, Category.id_comp]
  have hp := ringedToposCotangentMap_paste (p := p) (p₁ := f) (p₂ := g)
    (σP := ringedToposIsoSymm e) (chartFactor_baseEquality p A) hf hg h
  rw [hp, hv, chartFactor_pastedIso p, NatTrans.comp_app]
  exact Category.assoc ((totalPullbackTwoMorphismComparison e).inv.app L)
    ((totalPullbackCompositionComparison f g).hom.app L) _

end HodgeAtoms.Stack
