module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.paste_left.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe w u
theorem traceKernel_identity_comparison
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {A B P : Sheaf J CommRingCat.{w}} (g : A ⟶ P) (r : P ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] :
    let H := RingedToposMorphism.id B
    let η := RingedToposMorphism.Iso.refl H
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso B B H).choose_spec.2
    let l := RingedToposMorphism.inverseImageIdentityComparison J
    let p := l.hom.app A ≫ g
    let k := (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf B))).obj (cotangentCochainComplexOfSheafMap.{w} (g ≫ r))
    (ringedInverseImage H.geometric).map (g ≫ r) ≫ H.structureMap = p ≫ r ∧
    (RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫ l).inv.app A ≫ p = g ∧
    ((totalPullbackTwoMorphismComparison η).app k ≪≫
      (totalPullbackIdentityComparison B).app k).inv =
      (totalPullbackIdentityComparison B).inv.app k := by
  intro H η add der l p k
  refine ⟨?_, ?_, ?_⟩
  · exact (l.hom.naturality (g ≫ r)).trans (Category.assoc (l.hom.app A) g r).symm
  · have ht : RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso =
        Iso.refl (ringedInverseImage H.geometric) :=
      RingedToposMorphism.twoMorphismComparisonFunctoriality.1 H.geometric
    rw [ht]
    erw [Iso.refl_trans l]
    exact l.inv_hom_id_app_assoc A g
  · have ht : totalPullbackTwoMorphismComparison η = Iso.refl _ :=
      Iso.ext (totalPullbackTwoMorphismComparison_refl H)
    rw [ht]
    simp


set_option backward.isDefEq.respectTransparency false in
/-- Pull the identity-square computation of the conormal class through a
map of extensions. The last factor is specified on all kernel sections. -/
theorem traceKernel_conormal_paste
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R A P : Sheaf J CommRingCat.{u+1}} {S T : Sheaf K CommRingCat.{u+1}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (f : RingedToposMorphism R S) (g : A ⟶ P) (r : P ⟶ R) (q : T ⟶ S)
    (b : (ringedInverseImage f.geometric).obj P ⟶ T)
    (hb : (ringedInverseImage f.geometric).map r ≫ f.structureMap = b ≫ q)
    (hc : (ringedInverseImage f.geometric).map (g ≫ r) ≫ f.structureMap =
      ((ringedInverseImage f.geometric).map g ≫ b) ≫ q)
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap r)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing r))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap q)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing q))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation r e) (he' : isCotangentConormalTruncation q e') :
    let H := RingedToposMorphism.id R
    let η := RingedToposMorphism.Iso.refl H
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R H).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R H).choose_spec.2
    let l := RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫
      RingedToposMorphism.inverseImageIdentityComparison J
    let p := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ g
    let k := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap (g ≫ r))
    let t := (totalPullbackTwoMorphismComparison η).app k ≪≫
      (totalPullbackIdentityComparison R).app k
    ∃ hp : (ringedInverseImage H.geometric).map (g ≫ r) ≫ H.structureMap = p ≫ r,
      l.inv.app A ≫ p = g ∧
      ∃ c : (modulePullback R S f).obj (cotangentKernelInQuotientRing r) ⟶
        cotangentKernelInQuotientRing q,
        isConormalSectionMap r q f b c ∧
        ringedToposCotangentMap (g ≫ r) q f _ hc ≫ conormalTruncationMap e' =
          (ringedToposTotalLeftPullback R S f).map
            (t.inv ≫ ringedToposCotangentMap (g ≫ r) r H p hp ≫ conormalTruncationMap e) ≫
          ringedToposSinglePullbackComparison f (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map c := by
  intro H η add der l p k t
  obtain ⟨hp, hg, ht⟩ := traceKernel_identity_comparison g r
  obtain ⟨c, hsec, hsq⟩ := exists_conormalTruncationMap_baseChange r q f b hb he he'
  refine ⟨hp, hg, c, hsec, ?_⟩
  change t.inv = _ at ht
  have h := traceKernel_cotangent_left f g r q b hb hc hp
  dsimp only at h
  erw [h, Category.assoc, hsq, ht]
  simp only [Functor.map_comp, Category.assoc]
  rfl

end HodgeAtoms.Stack
