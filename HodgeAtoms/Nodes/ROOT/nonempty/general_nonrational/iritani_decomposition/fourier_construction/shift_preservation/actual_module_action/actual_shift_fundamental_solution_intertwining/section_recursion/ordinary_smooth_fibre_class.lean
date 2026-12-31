module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_cycle_smooth_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_fibre_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.euler_spec

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "ch[" Y "]" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y))))
local notation "HQ(" Y "," K ")" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) K
/-- The product in the cohomology of a smooth projective variety. -/
local notation "mul(" Y "," K "," a "," b ")" =>
  (@HMul.hMul (HQ(Y, K)) (HQ(Y, K)) (HQ(Y, K)) instHMul a b)

/-- The component of degree zero of a product with a class of degree two is zero. -/
theorem component_zero_degree_two_mul (X : TopCat.{0})
    (a : X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (z : OrdinaryCohomologyRing X ℚ) :
    DirectSum.component ℚ ℕ
      (fun r => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) 0
      ((DirectSum.of (fun r : ℕ => (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) r : Type)) 2 a : OrdinaryCohomologyRing X ℚ) * z) = 0 := by
  induction z using DirectSum.induction_on with
  | zero => rw [mul_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | of p b =>
    have h := (singularCohomologyCupAlgebra X ℚ).1 2 p a b
    refine (congrArg _ h).trans ?_
    exact DirectSum.of_eq_of_ne (β := fun r : ℕ => (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) r : Type)) (2 + p) 0 _ (by omega)

/-- For one homology class: an invariant of the total space with an insertion multiplied by the
pullback of the class of a smooth divisor is the sum of the invariants of the preimage over the
classes with the given pushforward. -/
@[blueprint "HodgeAtoms.descendantCorrelators_smooth_fibre_class"]
theorem descendantCorrelators_smooth_fibre_class (V V' Q D : SmoothProjectiveComplexVariety)
    (f : V.over ⟶ Q.over) [Smooth f.left] (j : V'.over ⟶ V.over) [IsClosedImmersion j.left]
    (g : V'.over ⟶ D.over) (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (cart : IsPullback j g f i)
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    (hloc : IsEtaleLocallyProduct f.left Q.structureMap)
    (u : (TopCat.of (ComplexPoint Q.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (hu : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![ch[Q] (DirectSum.of _ 2 u), y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1])
    [IsProper g.left] (n : ℕ) (δ : effectiveNumericalCurveClasses V'.structureMap)
    (hδ : properNumericalCurvePushforward g.left (Over.w g) δ.val = 0)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
      numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hβ : β ∈ representedStableMapHomologyClasses V.over
      (numericalInclusionPushforward j.left (Over.w j) δ))
    (w : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint V.over) ℚ) :
    (descendantCorrelators V (n + 1) (fun _ => 0)).1 β
        (Function.update w 0
          mul(V, ℚ, ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom
            (DirectSum.of _ 2 u), w 0)) =
      ∑ β' ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset with
          IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β,
        (descendantCorrelators V' (n + 1) (fun _ => 0)).1 β'
          (fun k => ordinaryCohomologyPullback ℚ (complexAnalytification.map j).hom (w k)) := by
  classical
  let ev := Stack.schemePowerProjTop V.over (n + 1)
  let ev' := Stack.schemePowerProjTop V'.over (n + 1)
  let J : schemePower V'.over (n + 1) ⟶ schemePower V.over (n + 1) :=
    schemePowerLift V.over (n + 1) (fun k => (Over.homMk
      (WidePullback.π (fun _ : Fin (n + 1) => V'.over.hom) k)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => V'.over.hom) k) :
        schemePower V'.over (n + 1) ⟶ V'.over) ≫ j)
  have square : ∀ k, complexAnalytification.map J ≫ ev k = ev' k ≫ complexAnalytification.map j := by
    intro k
    refine (complexAnalytification.map_comp _ _).symm.trans (Eq.trans ?_
      (complexAnalytification.map_comp _ _))
    exact congrArg (fun m => complexAnalytification.map m) (schemePowerLift_proj V.over (n + 1) _ k)
  have left : externalCupProduct ℚ (n + 1) ev (Function.update w 0
      mul(V, ℚ, ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom
            (DirectSum.of _ 2 u), w 0)) =
      ordinaryCohomologyPullback ℚ (ev 0).hom
        (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom (DirectSum.of _ 2 u)) *
        externalCupProduct ℚ (n + 1) ev w := by
    let c : (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) 2 := TopCat.singularCohomologyMap (complexAnalytification.map f) 2 u
    have h : (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom
        (DirectSum.of _ 2 u) : HQ(V, ℚ)) = DirectSum.of _ 2 c :=
      Stack.ordinaryCohomologyPullback_lof ℚ (complexAnalytification.map f) 2 u
    exact (congrArg (fun z : HQ(V, ℚ) => externalCupProduct ℚ (n + 1) ev
        (Function.update w 0 (z * w 0))) h).trans
      ((externalCupProduct_update_mul_even ℚ (n + 1) ev 0 even_two c w).trans
        (congrArg (fun z : HQ(V, ℚ) => ordinaryCohomologyPullback ℚ (ev 0).hom z *
          externalCupProduct ℚ (n + 1) ev w) h).symm)
  have right : externalCupProduct ℚ (n + 1) ev' (fun k =>
      ordinaryCohomologyPullback ℚ (complexAnalytification.map j).hom (w k)) =
      ordinaryCohomologyPullback ℚ (complexAnalytification.map J).hom
        (externalCupProduct ℚ (n + 1) ev w) := by
    refine Eq.trans ?_ (externalCupProduct_precomp ℚ (complexAnalytification.map J) (n + 1) ev w)
    refine (externalCupProduct_eq_list_prod ℚ (n + 1) ev' _).trans (Eq.trans ?_
      (externalCupProduct_eq_list_prod ℚ (n + 1) (fun k => complexAnalytification.map J ≫ ev k)
        w).symm)
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    refine Eq.trans ?_ (congrArg (fun m : TopCat.of (ComplexPoint (schemePower V'.over (n + 1))) ⟶
      TopCat.of (ComplexPoint V.over) => ordinaryCohomologyPullback ℚ m.hom (w k)) (square k)).symm
    exact (ordinaryCohomologyPullback_comp_ℚ (ev' k).hom (complexAnalytification.map j).hom (w k)).symm
  have dimension : ∀ β' ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset.filter
      (fun β' => IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β),
      Stack.gwVirtualDimension V (n + 1) β = Stack.gwVirtualDimension V' (n + 1) β' + 1 := by
    intro β' h
    have h' := Finset.mem_filter.mp h
    obtain rfl := h'.2
    exact gwVirtualDimension_smooth_fibre V V' Q D f j g i cart dim (n + 1) δ hδ β'
      ((Set.Finite.mem_toFinset _).mp h'.1)
  have cases := descendantCorrelators_zero_apply_cases V (n + 1) β (Function.update w 0
    mul(V, ℚ, ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom
            (DirectSum.of _ 2 u), w 0))
  by_cases hpos : 0 < Stack.gwVirtualDimension V (n + 1) β
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, Stack.gwVirtualDimension V (n + 1) β = ((d + 1 : ℕ) : ℤ) :=
      ⟨(Stack.gwVirtualDimension V (n + 1) β).toNat - 1, by omega⟩
    refine (cases.2 (d + 1) hd).trans ?_
    refine (congrArg (fun x => mixedKroneckerPairing ℚ _ (2 * (d + 1))
      (DirectSum.component ℚ ℕ _ (2 * (d + 1)) x) _) left).trans ?_
    refine (evaluationCycleClass_smooth_fibre V V' Q D f j g i cart dim hloc u hu n δ hδ huniq β hβ
      d hd (externalCupProduct ℚ (n + 1) ev w)).trans (Finset.sum_congr rfl fun β' h => ?_)
    have hd' : Stack.gwVirtualDimension V' (n + 1) β' = (d : ℤ) := by
      have := dimension β' h
      omega
    refine Eq.trans ?_ ((descendantCorrelators_zero_apply_cases V' (n + 1) β' _).2 d hd').symm
    exact (congrArg (fun x => mixedKroneckerPairing ℚ _ (2 * d)
      (DirectSum.component ℚ ℕ _ (2 * d) x) _) right).symm
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun β' h => ?_).symm
    · rcases (not_lt.mp hpos).lt_or_eq with h | h
      · exact cases.1 h
      · refine (cases.2 0 (h.trans Nat.cast_zero.symm)).trans ?_
        refine (congrArg (fun x => mixedKroneckerPairing ℚ _ (2 * 0)
          (DirectSum.component ℚ ℕ _ (2 * 0) x) _) left).trans ?_
        let c : (TopCat.of (ComplexPoint V.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2 := TopCat.singularCohomologyMap (complexAnalytification.map f) 2 u
        have h1 : (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom
            (DirectSum.of _ 2 u) : HQ(V, ℚ)) = DirectSum.of _ 2 c :=
          Stack.ordinaryCohomologyPullback_lof ℚ (complexAnalytification.map f) 2 u
        have h2 : ordinaryCohomologyPullback ℚ (ev 0).hom (ordinaryCohomologyPullback ℚ
            (complexAnalytification.map f).hom (DirectSum.of _ 2 u)) =
            DirectSum.of _ 2 (TopCat.singularCohomologyMap (ev 0) 2 c) :=
          (congrArg (fun z : HQ(V, ℚ) => ordinaryCohomologyPullback ℚ (ev 0).hom z) h1).trans
            (Stack.ordinaryCohomologyPullback_lof ℚ (ev 0) 2 c)
        have h3 := (congrArg (fun z => DirectSum.component ℚ ℕ
          (fun r => ↥((TopCat.of (ComplexPoint (schemePower V.over (n + 1)))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) 0
          (z * externalCupProduct ℚ (n + 1) ev w)) h2).trans
          (component_zero_degree_two_mul (TopCat.of (ComplexPoint (schemePower V.over (n + 1))))
            (TopCat.singularCohomologyMap (ev 0) 2 c) (externalCupProduct ℚ (n + 1) ev w))
        refine (congrArg (fun x => mixedKroneckerPairing ℚ
          (TopCat.of (ComplexPoint (schemePower V.over (n + 1)))) (2 * 0) x _) h3).trans ?_
        exact LinearMap.congr_fun (map_zero (mixedKroneckerPairing ℚ
          (TopCat.of (ComplexPoint (schemePower V.over (n + 1)))) (2 * 0))) _
    · refine (descendantCorrelators_zero_apply_cases V' (n + 1) β' _).1 ?_
      have := dimension β' h
      omega

end HodgeAtoms
