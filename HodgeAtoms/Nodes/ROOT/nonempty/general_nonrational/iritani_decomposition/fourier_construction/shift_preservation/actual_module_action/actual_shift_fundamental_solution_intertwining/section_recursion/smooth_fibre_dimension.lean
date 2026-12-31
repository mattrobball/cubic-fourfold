module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_square_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.tangent_chern_pairing.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_dimension.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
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

local notation "Kr(" X ", " a ", " z ")" =>
  ((TopCat.integralKronecker X 2 ((TopCat.integralCohomologyEquiv X 2).symm
    ((cochainModelComparison ℤ X 2).hom a))) (IntegralKronecker.homologyComparison X 2 z))

/-- For a class contracted to a smooth divisor, the virtual dimension of the stable maps to the total space
is one more than the virtual dimension of the stable maps to the preimage of the divisor. -/
@[blueprint "HodgeAtoms.gwVirtualDimension_smooth_fibre"]
theorem gwVirtualDimension_smooth_fibre (V V' Q D : SmoothProjectiveComplexVariety)
    (f : V.over ⟶ Q.over) [Smooth f.left] (j : V'.over ⟶ V.over) [IsClosedImmersion j.left]
    (g : V'.over ⟶ D.over) (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (cart : IsPullback j g f i)
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    [IsProper g.left] (n : ℕ) (δ : effectiveNumericalCurveClasses V'.structureMap)
    (hδ : properNumericalCurvePushforward g.left (Over.w g) δ.val = 0)
    (β' : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (hβ' : β' ∈ representedStableMapHomologyClasses V'.over δ) :
    Stack.gwVirtualDimension V n
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β') =
      Stack.gwVirtualDimension V' n β' + 1 := by
  classical
  letI := ComplexPoint.secondCountableTopology V.over
  letI := ComplexPoint.secondCountableTopology V'.over
  letI := ComplexPoint.secondCountableTopology Q.over
  letI := ComplexPoint.secondCountableTopology D.over
  let v := TopologicalSpace.dim V.over.left
  let v' := TopologicalSpace.dim V'.over.left
  let q := TopologicalSpace.dim Q.over.left
  let d := TopologicalSpace.dim D.over.left
  letI hV : SmoothOfRelativeDimension v V.over.hom := inferInstance
  letI hV' : SmoothOfRelativeDimension v' V'.over.hom := inferInstance
  letI hQ : SmoothOfRelativeDimension q Q.over.hom := inferInstance
  letI hD : SmoothOfRelativeDimension d D.over.hom := inferInstance
  letI : SmoothOfRelativeDimension v (V.over.left ↘ S) := hV
  letI : SmoothOfRelativeDimension v' (V'.over.left ↘ S) := hV'
  letI : SmoothOfRelativeDimension q (Q.over.left ↘ S) := hQ
  letI : SmoothOfRelativeDimension d (D.over.left ↘ S) := hD
  letI : SmoothOfRelativeDimension v V.structureMap := hV
  letI : SmoothOfRelativeDimension v' V'.structureMap := hV'
  have hi' : AlgebraicGeometry.IsIntegral V'.over.left := V'.isIntegral
  obtain ⟨hdim, N, ⟨φ⟩, ⟨ψ⟩⟩ := tangentDeterminant_fibre_square
    (show IsPullback j.left g.left f.left i.left from cart.map (Over.forget S))
    (Over.w f) (Over.w g) (Classical.arbitrary V'.over.left) v q v' d
  -- the class is contracted by the projection to the divisor
  let _ : D.scheme.Over S := ⟨D.structureMap⟩
  have hproj : IsGrothendieckProjective (D.scheme ↘ S) :=
    smoothProjectiveComplexVariety_isGrothendieckProjective D
  obtain ⟨H, hH⟩ := projectiveHasAmpleInvertibleSheaf ℂ D.scheme
  have hg0 : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map g) β' = 0 :=
    contracted_stable_map_integral_pushforward_zero V' D g (Over.w g) H hH δ hδ hβ'
  have hjf0 : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (j ≫ f)) β' = 0 := by
    rw [cart.w, Functor.map_comp, IntegralKronecker.integralHomologyMap_comp]
    let F := IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i)
    exact (congrArg (fun z => F z) hg0).trans (map_zero F)
  have hzero : ∀ (B : SmoothProjectiveComplexVariety) (b : ℕ) [SmoothOfRelativeDimension b B.over.hom]
      [SecondCountableTopology (ComplexPoint B.over)] (k : V'.over ⟶ B.over)
      (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.over.left),
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map k) β' = 0 →
      Kr(TopCat.of (ComplexPoint V'.over), algebraicLineBundleFirstChernClass V'.over v'
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback k.left).obj L), β') = 0 := by
    intro B b _ _ k L hk
    rw [← algebraicLineBundleFirstChernClass_pullback V'.over B.over v' b k L]
    refine (IntegralKronecker.pairing_naturality 2 (complexAnalytification.map k) _ β').trans ?_
    rw [hk, map_zero, map_zero]
  have hadd : ∀ L M : TauCeti.AlgebraicGeometry.InvertibleSheaf V'.over.left,
      Kr(TopCat.of (ComplexPoint V'.over), algebraicLineBundleFirstChernClass V'.over v'
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M), β') =
      Kr(TopCat.of (ComplexPoint V'.over), algebraicLineBundleFirstChernClass V'.over v' L, β') +
      Kr(TopCat.of (ComplexPoint V'.over), algebraicLineBundleFirstChernClass V'.over v' M, β') := by
    intro L M
    rw [algebraicLineBundleFirstChernClass_tensor, map_add, map_add, map_add]
    rfl
  have hchernV : (tangentFirstChernClass V.over v).2.2
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β') =
      Kr(TopCat.of (ComplexPoint V'.over), algebraicLineBundleFirstChernClass V'.over v' N, β') := by
    refine (tangentFirstChernClass_pairing V.over v _).trans ?_
    refine (IntegralKronecker.pairing_naturality 2 (complexAnalytification.map j) _ β').symm.trans ?_
    rw [tangentDeterminantFirstChern V v]
    refine (congrArg (fun a => Kr(TopCat.of (ComplexPoint V'.over), a, β'))
      ((algebraicLineBundleFirstChernClass_pullback V'.over V.over v' v j _).trans
        (algebraicLineBundleFirstChernClass_eq_of_iso V'.over v' φ))).trans ?_
    exact (hadd _ _).trans ((congrArg (_ + ·) (hzero Q q (j ≫ f) _ hjf0)).trans (add_zero _))
  have hchernV' : (tangentFirstChernClass V'.over v').2.2 β' =
      Kr(TopCat.of (ComplexPoint V'.over), algebraicLineBundleFirstChernClass V'.over v' N, β') := by
    refine (tangentFirstChernClass_pairing V'.over v' _).trans ?_
    rw [tangentDeterminantFirstChern V' v', algebraicLineBundleFirstChernClass_eq_of_iso V'.over v' ψ]
    exact (hadd _ _).trans ((congrArg (_ + ·) (hzero D d g _ hg0)).trans (add_zero _))
  have arith : ∀ a b x y m : ℤ, a = b + 1 → x = y → a + x + m - 3 = b + y + m - 3 + 1 := by
    intros
    omega
  exact (Stack.gwVirtualDimension_eq V v n _).trans
    ((arith _ _ _ _ _ (by omega) (hchernV.trans hchernV'.symm)).trans
      (congrArg (· + 1) (Stack.gwVirtualDimension_eq V' v' n β')).symm)

end HodgeAtoms
