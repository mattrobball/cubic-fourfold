module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.two_comp
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyComp
import Mathlib.CategoryTheory.Abelian.Exact
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_normalization

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_composite
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.SheafOfModules HodgeAtoms.Stack
namespace HodgeAtoms
universe w
set_option backward.isDefEq.respectTransparency false
local notation "cochain" => ComplexShape.up ℤ

/-- Compose normalized comparisons for ringed topos pullbacks. -/
theorem normalizedRingedPullbackComp
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {I : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf I CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (g : RingedToposMorphism R S) (h : RingedToposMorphism S T)
    (f : RingedToposMorphism R T) (e : RingedToposMorphism.Iso f (RingedToposMorphism.comp g h))
    [(modulePullback R S g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S g).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback S T h).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T h).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T f).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    [(modulePullback R T (RingedToposMorphism.comp g h)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp g h)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain)]
    (j : ℤ)
    (i : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) j ⋙ modulePullback R S g ≅
      ringedToposTotalLeftPullback R S g ⋙ DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) j)
    (hi : IsDerivedPullbackHomologyComparison g j i)
    (k : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) j ⋙ modulePullback S T h ≅
      ringedToposTotalLeftPullback S T h ⋙ DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) j)
    (hk : IsDerivedPullbackHomologyComparison h j k) :
    let A := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) j
    let B := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) j
    let J := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) j
    let t := modulePullbackTwoIso.{w} e ≪≫ modulePullbackCompIso.{w} g h
    let v := totalPullbackTwoMorphismComparison.{w} e ≪≫ totalPullbackCompositionComparison.{w} g h
    ∃ c : A ⋙ modulePullback R T f ≅ ringedToposTotalLeftPullback R T f ⋙ J,
      IsDerivedPullbackHomologyComparison f j c ∧
      ∀ K, (modulePullback S T h).map (i.hom.app K) ≫ k.hom.app ((ringedToposTotalLeftPullback R S g).obj K) =
        t.inv.app (A.obj K) ≫ c.hom.app K ≫ J.map (v.hom.app K) := by
  intro A B J t v
  let F := modulePullback R S g
  let G := modulePullback S T h
  let W := modulePullback R T f
  let L := ringedToposTotalLeftPullback R S g
  let P := ringedToposTotalLeftPullback S T h
  let c : A ⋙ W ≅ ringedToposTotalLeftPullback R T f ⋙ J :=
    Functor.isoWhiskerLeft A t ≪≫ (Functor.associator A F G).symm ≪≫
      Functor.isoWhiskerRight i G ≪≫ Functor.associator L B G ≪≫
      Functor.isoWhiskerLeft L k ≪≫ (Functor.associator L P J).symm ≪≫
      Functor.isoWhiskerRight v.symm J
  have hc (K) : c.hom.app K = t.hom.app (A.obj K) ≫ G.map (i.hom.app K) ≫
      k.hom.app (L.obj K) ≫ J.map (v.inv.app K) := by
    simp only [c, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app]
    erw [Category.id_comp, Category.id_comp, Category.id_comp]
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨hF,h₁⟩ := IsDerivedPullbackHomologyComparison.exists g j i hi
    obtain ⟨hG,h₂⟩ := IsDerivedPullbackHomologyComparison.exists h j k hk
    have : (F ⋙ G).PreservesHomology := Stacks.CategoryTheory.Functor.preservesHomology_comp F G
    have hW : W.PreservesHomology := by
      refine ((Functor.exact_tfae W).out 2 3).1 fun D hD => ?_
      exact (ShortComplex.exact_iff_of_iso (D.mapNatIso t.symm)).1 (hD.map (F ⋙ G))
    apply (IsDerivedPullbackHomologyComparison_iff f j c).mpr
    refine ⟨hW, fun M => ?_⟩
    rw [hc]
    exact pullbackCochainNormalization F G W t j P k M _ _ (v.app (DerivedCategory.Q.obj M))
      (i.hom.app (DerivedCategory.Q.obj M))
      ((ringedToposPullbackCochainComparison R S g).app M)
      ((ringedToposPullbackCochainComparison S T h).app ((F.mapHomologicalComplex cochain).obj M))
      ((ringedToposPullbackCochainComparison R T f).app M)
      (actionCochainComparisonComp g h f e M) (h₁ M) (h₂ _)
  · intro K
    rw [hc]
    simp only [Category.assoc, ← J.map_comp, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
    erw [J.map_id, Category.comp_id]

end HodgeAtoms
