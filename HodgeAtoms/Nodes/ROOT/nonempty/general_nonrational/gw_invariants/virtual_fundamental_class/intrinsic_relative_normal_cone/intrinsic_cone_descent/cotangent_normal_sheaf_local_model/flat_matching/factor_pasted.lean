module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

/-- The pasted pullback inverse uses the inverse factorization followed by composition. -/
theorem chartFactor_pastedIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism R S)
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
    (ringedToposPastedPullbackComp f g p (ringedToposIsoSymm e)).inv =
      (totalPullbackTwoMorphismComparison e).inv ≫ (totalPullbackCompositionComparison f g).hom := by
  intro B f g e
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose_spec.2
  rw [ringedToposPastedPullbackComp_inv f g p (ringedToposIsoSymm e),
    totalPullbackTwoMorphismComparison_symm e]

end HodgeAtoms.Stack
