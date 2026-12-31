module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_two_fibre_product_fst_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_snd_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.base_change_points_two_fibre_product_homeomorph
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- A matching of two marked stable-map stacks along their node evaluations is proper.
Consequently every gluing map from it to another stable-map stack is proper. -/
theorem qrrFlowGRRMatchingProper (A : SmoothProjectiveComplexVariety)
    {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (d₁ d₂ d : H₂(A)) (U : StackOver B₀) (hU : IsSeparatedDMFiniteType U)
    (a : StackOver.Hom U M(A,n₁,d₁)) (b : StackOver.Hom U M(A,n₂,d₂))
    (cart : IsTwoCartesian a.left b.left ev(A,n₁,d₁,i₁) ev(A,n₂,d₂,i₂))
    (ι : StackOver.Hom U M(A,k,d)) :
    dmFiniteTypeProperStacks.IsProperStack U ∧
    IsProperMorphismDMStacks hU (stableMapDMRealization_dm A k d) ι := by
  have evHom (n : ℕ) (i : Fin n) (δ : H₂(A)) :
      ∃ f : StackOver.Hom M(A,n,δ) (schemeOverStack A.over), f.left = ev(A,n,δ,i) := by
    let l : schemePower A.over n ⟶ A.over :=
      Over.homMk (WidePullback.π (fun _ : Fin n => A.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => A.over.hom) i)
    have hl : (schemeStackMap l.left).vcomp (schemeStackMap A.over.hom) =
        schemeStackMap (schemePower A.over n).hom ≫ 𝟙 (schemeStack B₀) := by
      rw [← schemeStackMap_comp_eq, Category.comp_id, Over.w]
    let r : StackOver.Hom (schemeOverStack (schemePower A.over n)) (schemeOverStack A.over) :=
      ⟨schemeStackMap l.left, 𝟙 _, hl⟩
    exact ⟨show M(A,n,δ).toOver ⟶ (schemeOverStack A.over).toOver from
      evaluationProductMorphism A n δ ≫ r, rfl⟩
  obtain ⟨x,hx⟩ := evHom n₁ i₁ d₁
  obtain ⟨y,hy⟩ := evHom n₂ i₂ d₂
  have pA : IsProper A.over.hom := AlgebraicGeometry.IsProjective.isProper (h := A.projective)
  have hA : IsSeparatedDMFiniteType (schemeOverStack A.over) := schemeStackOver_dm_ft A.over
  have hL := stableMapDMRealization_dm A n₁ d₁
  have hR := stableMapDMRealization_dm A n₂ d₂
  have px := properDMStack_hom_isProper hL hA (stableMapDMRealization_properties.{0} A n₁ d₁).2.2.2.2.2 x
  have pb : IsProperMorphismDMStacks hU hR b :=
    isProperMorphismDMStacks_of_isTwoCartesian hL hA hU hR px (g := y) (g' := a)
      (by rw [hx,hy]; exact cart)
  have hB := baseStackL_dm ℂ
  have pr := properDMStack_hom_isProper hR hB (stableMapDMRealization_properties.{0} A n₂ d₂).2.2.2.2.2
    (toBaseHomL M(A,n₂,d₂))
  have prop : dmFiniteTypeProperStacks.IsProperStack U := by
    apply isProperStack_of_isProperMorphismDMStacks_toBase hU hB
      (dmStackProperComposition hU hR hB b _ pb pr)
    rw [CategoryTheory.Over.comp_left, toBaseHomL_left]
    exact Over.w b
  exact ⟨prop, properDMStack_hom_isProper hU _ prop ι⟩

end HodgeAtoms
