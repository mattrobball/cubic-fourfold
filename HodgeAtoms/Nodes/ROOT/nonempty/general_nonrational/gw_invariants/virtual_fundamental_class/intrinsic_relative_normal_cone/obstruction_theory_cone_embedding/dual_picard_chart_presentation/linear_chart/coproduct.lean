module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.noetherian_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.summands
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option backward.isDefEq.respectTransparency false in
/-- Two-term presentations glue on disjoint étale charts. -/
theorem hasLocalPresentation_coproduct
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E : DerivedCategory (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    {I : Type} (V : I → Scheme.{0}) [IsLocallyNoetherian (∐ V)]
    (w : ∀ i, (schemeStack (V i)).toSchPseudofunctor ⟶
      X.toSchPseudofunctor)
    (u : (schemeStack (∐ V)).toSchPseudofunctor ⟶
      X.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (hi : ∀ i, Nonempty (schemeStackMap (Sigma.ι V i) ≫ u ≅ w i))
    (hw : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (w i))
    (hp : ∀ i, HasLocalPresentation hX E (w i)) :
    HasLocalPresentation hX E u := by
  classical
  unfold HasLocalPresentation at hp ⊢
  choose hv loc P hz hfree e using hp
  let : ∀ i, HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack (V i)).toSchPseudofunctor))) := loc
  let y := schemeStack_isDeligneMumford (∐ V)
  let L := smallEtaleHasDerivedCategory (schemeStack (∐ V))
  obtain ⟨M, N, D, a, b, comm⟩ := exists_etaleArrow_coproduct V
    (fun i => (P i).X (-1)) (fun i => (P i).X 0) (fun i => (P i).d (-1) 0)
    (fun i => hfree i _ (.inl rfl)) (fun i => hfree i _ (.inr rfl))
  let m := (normalChartEtaleModule (∐ V)).map D.hom
  have r : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let K := HomologicalComplex.double m r
  refine ⟨y, L, K, HomologicalComplex.isZero_double_X m r, ?_, ?_⟩
  · intro n hn
    rcases hn with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree.{1, 1, 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack (∐ V)).toSchPseudofunctor))).prop_of_iso
        (HomologicalComplex.doubleXIso₀ m r).symm
        (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree _ M)
    · exact (SheafOfModules.isFiniteLocallyFree.{1, 1, 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack (∐ V)).toSchPseudofunctor))).prop_of_iso
        (HomologicalComplex.doubleXIso₁ m r (by decide)).symm
        (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree _ N)
  · refine dmDerivedIso_of_coproduct V y hv K ((dmStackDerivedPullback u hX y).obj E) ?_
    intro i
    let f := schemeStackMap (Sigma.ι V i)
    let j := (dmDerivedPullbackCompIso u f hX y (hv i)).symm ≪≫
      dmEtaleDerivedTwoMorphism hX (hv i) (hi i).some
    obtain ⟨k⟩ := dmDerivedPullback_doubleIso (Sigma.ι V i) D.hom (P i) (hz i) (a i) (b i) (comm i)
    exact ⟨j.app E ≪≫ (e i).some ≪≫ k.symm⟩

end HodgeAtoms
