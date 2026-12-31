module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

theorem coneSpecialization_compositionPasted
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
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    let α := (ringedInverseImage p.geometric).map φ
    let L := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)
    (coneSpecialization_compositionIso p φ).choose.hom =
      (ringedToposPastedPullbackComp f g p (ringedToposIsoSymm e)).inv.app L ≫
        (ringedToposTotalLeftPullback B S g).map
          (ringedToposCotangentMap φ α f (𝟙 _) (by change α ≫ 𝟙 _ = 𝟙 _ ≫ α; simp)) ≫
        (ringedToposPullbackCochainComparison B S g).app (cotangentCochainComplexOfSheafMap α) := by
  intro B f g e α L
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose_spec.2
  rw [ringedToposPastedPullbackComp_inv, totalPullbackTwoMorphismComparison_symm,
    NatTrans.comp_app]
  erw [Category.assoc]
  exact (coneSpecialization_compositionIso p φ).choose_spec.1
end HodgeAtoms.Stack
