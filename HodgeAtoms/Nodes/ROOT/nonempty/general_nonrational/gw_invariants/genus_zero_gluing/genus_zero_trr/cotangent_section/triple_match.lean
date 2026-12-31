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

import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.match_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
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

set_option quotPrecheck false in
/-- The value at the mark `i` of the stable map object `w` over `T`. -/
local notation "evat(" Y "," n "," β "," i "," T "," w ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj w) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i

theorem trrEvaluationHom (A : SmoothProjectiveComplexVariety) (n : ℕ) (i : Fin n) (δ : H₂(A)) :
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

theorem trrMatchAtlas {X : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (sX : IsSmoothOver X) {Z : Over B₀} (x : StackOver.Hom X (schemeOverStack Z)) :
    ∃ (P : Over B₀) (p : StackOver.Hom (schemeOverStack P) X) (i : P ⟶ Z),
      IsRepresentableWith (HoldsViaSome @Etale) p.left ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p.left ∧
      p.left.vcomp x.left = schemeStackMap i.left ∧ Smooth P.hom := by
  obtain ⟨U, pU, hEt, hSurj⟩ := hX.1.exists_etale_atlas
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) pU := by
    refine ⟨hEt.1, hEt.2.1, fun S s => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt.2.2 S s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let 𝒜 : SmoothAtlas X.X.toSchPseudofunctor :=
    ⟨U, pU, hSm, hSurj⟩
  let P : Over B₀ := Over.mk (X.atlasStr 𝒜)
  let p : StackOver.Hom (schemeOverStack P) X :=
    Over.homMk 𝒜.map (vcomp_eq_schemeStackMap_atlasStr (B := X) 𝒜)
  obtain ⟨i, hi⟩ := exists_schemeStackMap_eq_vcomp (X := X.X) (S0 := Z.left)
    (T := P.left) x.left p.left
  have wi : i ≫ Z.hom = P.hom := by
    apply eq_of_schemeStackMap_eq
    rw [schemeStackMap_comp_eq, hi]
    exact Over.w (show (schemeOverStack P).toOver ⟶ (schemeOverStack Z).toOver from p ≫ x)
  exact ⟨P, p, Over.homMk i wi, hEt, hSurj, hi.symm,
    (isSmoothOver_iff_forall_atlas X hX.1.isAlgebraicStack).mp sX 𝒜⟩

theorem trrProjectiveMatch (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) B₀)))
    {X : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (pX : dmFiniteTypeProperStacks.IsProperStack X) {r : ℤ}
    (sX : SmoothAlgebraicStackOfDimension X r) (x : StackOver.Hom X (schemeOverStack A.over))
    {n : ℕ} (i : Fin n) (δ : H₂(A)) :
    ∃ (U : StackOver B₀) (_hU : IsSeparatedDMFiniteType U)
      (a : StackOver.Hom U X) (b : StackOver.Hom U M(A,n,δ)),
      dmFiniteTypeProperStacks.IsProperStack U ∧
      SmoothAlgebraicStackOfDimension U (r + gwVirtualDimension A n δ - TopologicalSpace.dim A.over.left) ∧
      IsTwoCartesian a.left b.left x.left ev(A,n,δ,i) ∧
      ∀ (T : Scheme.{0}) (z : U.X.toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj A.over.left) ((x.left.app ⟨op T⟩).toFunctor.obj
          ((a.left.app ⟨op T⟩).toFunctor.obj z)) =
          evat(A,n,δ,i,T,((b.left.app ⟨op T⟩).toFunctor.obj z)) := by
  obtain ⟨y,hy⟩ := trrEvaluationHom A n i δ
  have pA : IsProper A.over.hom := AlgebraicGeometry.IsProjective.isProper (h := A.projective)
  have hZ : IsSeparatedDMFiniteType (schemeOverStack A.over) := schemeStackOver_dm_ft A.over
  have hR := stableMapDMRealization_dm A n δ
  let U := StackOver.twoFibreProduct x y
  let a := StackOver.twoFibreProductFst x y
  let b := StackOver.twoFibreProductSnd x y
  have hU : IsSeparatedDMFiniteType U := twoFibreProduct_dmFiniteType hR hZ hX y x
  have cart := twoFibreProduct_cartesian x y
  have px := properDMStack_hom_isProper hX hZ pX x
  have pb : IsProperMorphismDMStacks hU hR b :=
    isProperMorphismDMStacks_of_isTwoCartesian hX hZ hU hR px (g := y) (g' := a) cart
  have hB := baseStackL_dm ℂ
  have pr := properDMStack_hom_isProper hR hB (stableMapDMRealization_properties.{0} A n δ).2.2.2.2.2
    (toBaseHomL M(A,n,δ))
  have prop : dmFiniteTypeProperStacks.IsProperStack U := by
    apply isProperStack_of_isProperMorphismDMStacks_toBase hU hB
      (dmStackProperComposition hU hR hB b _ pb pr)
    rw [CategoryTheory.Over.comp_left, toBaseHomL_left]
    exact Over.w b
  rw [hy] at cart
  refine ⟨U,hU,a,b,prop,?_,cart,?_⟩
  · have dim : SmoothAlgebraicStackOfDimension M(A,n,δ) (gwVirtualDimension A n δ) := by
      have h := qrrFlowGRRProjectiveAmbient_smooth A m hA n δ
      exact ⟨hR.1.isAlgebraicStack, h, qrrExpectedDimension A m hA n δ h⟩
    obtain ⟨P,p,u,pe,ps,pu,su⟩ := trrMatchAtlas hX sX.2.1 x
    obtain ⟨Q,q,v,qe,qs,qv,sv⟩ := qrrEvaluationAtlas A m hA n i δ dim.2.1
    have sA : SmoothOfRelativeDimension (TopologicalSpace.dim A.over.left) A.structureMap := by
      change SmoothOfRelativeDimension (TopologicalSpace.dim A.scheme) A.structureMap
      infer_instance
    exact trrSmoothMatchDimension (Z := A.over) (a := a) (b := b) cart hU hX hR
      p q u v pe ps qe qs pu qv su sv _ sA _ _ sX dim
  · intro T z
    have h := eq_of_hom_schemeFibre (T := A.over.left)
      (((twoFibreProductComm x.left y.left).hom.as.app ⟨op T⟩).toNatTrans.app z)
    change (x.left.app ⟨op T⟩).toFunctor.obj ((a.left.app ⟨op T⟩).toFunctor.obj z) =
      (y.left.app ⟨op T⟩).toFunctor.obj ((b.left.app ⟨op T⟩).toFunctor.obj z) at h
    rw [h, hy]
    rfl

end HodgeAtoms
