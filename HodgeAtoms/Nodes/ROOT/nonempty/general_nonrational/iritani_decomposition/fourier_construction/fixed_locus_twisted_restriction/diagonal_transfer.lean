module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothIntersectionProduct
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.DimensionDropApplications
import Mathlib.LinearAlgebra.TensorProduct.Lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public import Mathlib.Data.Finset.Sort
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.power_head
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_intersection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinTransversal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.homogeneous_degree
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_matched
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.node_functionals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.over_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration_eq_mixed_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DirectSum TensorProduct Classical
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- Transfer an arbitrary rational test on a matched product across the node.
The second space can carry a graph cycle, so the earlier tests need not come
from powers of the target. -/
theorem bigJFixed_diagonalTransfer (Y L U R W : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension E U.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left + E) R.over.hom]
    [SmoothOfRelativeDimension (D + E) W.over.hom]
    (a : L.over ⟶ Y.over) (b : R.over ⟶ Y.over) (t : R.over ⟶ U.over)
    (l : W.over ⟶ L.over) (r : W.over ⟶ R.over)
    [LocallyOfFiniteType l.left] [LocallyOfFiniteType r.left]
    (hr : IsPullback b.left t.left Y.over.hom U.over.hom)
    (hp : IsPullback l.left r.left a.left b.left)
    (i j : ℤ) :
    letI : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
      fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
    letI : ∀ V : SmoothProjectiveComplexVariety, LocallyOfFiniteType (V.over.left ↘ Spec (.of ℂ)) :=
      fun V => inferInstanceAs (LocallyOfFiniteType V.over.hom)
    ∀ (x : ChowGroup L.over.left i) (y : ChowGroup R.over.left j),
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    let c := (D : ℤ) - i
    let d := ((N + E : ℕ) : ℤ) - j
    let k := i + j - (N : ℤ)
    let O := fun X => OrdinaryCohomologyRing (ComplexPoint X) ℚ
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show O X' →ₐ[ℚ] O X from ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom
    let ev := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) (z : ChowGroup V.over.left n) =>
      (totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint V.over))).flip
        (projectiveCycleClassTotal V.over n (1 ⊗ₜ[ℤ] z))
    ∀ (z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) W.over.hom k),
    chowGroupToCodimension W.over.hom k (c + d) z =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.over.hom c d
        (Stacks.Chow.codimensionGysin W.over.hom L.over.hom (Over.w l) c
          (chowGroupToCodimension L.over.hom i c (tauCeti_chowEquiv L.over.hom i x)))
        (Stacks.Chow.codimensionGysin W.over.hom R.over.hom (Over.w r) d
          (chowGroupToCodimension R.over.hom j d (tauCeti_chowEquiv R.over.hom j y))) →
    ∀ B : O R.over, ∃ u : O Y.over,
      (∀ v, integral (v * u) = ev R j y (pull b v * B)) ∧
      ∀ A : O L.over, ev W k ((tauCeti_chowEquiv W.over.hom k).symm z) (pull l A * pull r B) =
        ev L i x (A * pull a u) := by
  intro x y TY H N eQ integral c d k O pull ev z hz B
  let obj (X : SmoothProjectiveComplexVariety) : (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨X.over, inferInstanceAs (Smooth X.over.hom), stacksIsProjective_of_isProjective X.over.hom⟩
  let : IsLocallyNoetherian (obj L).obj.left := LocallyOfFiniteType.isLocallyNoetherian L.over.hom
  let : IsLocallyNoetherian (obj R).obj.left := LocallyOfFiniteType.isLocallyNoetherian R.over.hom
  let : IsLocallyNoetherian (obj W).obj.left := LocallyOfFiniteType.isLocallyNoetherian W.over.hom
  let : LocallyOfFiniteType ((obj W).obj.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType W.over.hom)
  let : LocallyOfFiniteType ((obj L).obj.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType L.over.hom)
  let : LocallyOfFiniteType ((obj R).obj.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType R.over.hom)
  let tr := fun (X : Over (Spec (.of ℂ))) (n : ℕ)
      [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension n X.hom]
      [IsProjective X.hom] (v : O X) =>
    ((TopCat.of (ComplexPoint X)).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ (2 * n) (v (2 * n))).hom (rationalFundamentalClass n X)
  have htr (v : O Y.over) : integral v = tr Y.over N v :=
    (rationalIntegration_eq_mixedKroneckerPairing Y N v).trans
      (mixedKroneckerPairing_rat_apply _ _ _ _)
  obtain ⟨left,right,hleft,hright⟩ := trrNode_functionals Y
  let G : Module.Dual ℚ (O Y.over) :=
    (ev R j y).comp ((LinearMap.mulRight ℚ B).comp (pull b).toLinearMap)
  refine ⟨right G,hright G,?_⟩
  intro A
  let F : Module.Dual ℚ (O Y.over) :=
    (ev L i x).comp ((LinearMap.mulLeft ℚ A).comp (pull a).toLinearMap)
  let ξ := trrBetti_linear (obj L) c i (1 ⊗ₜ[ℤ] x)
  let η := trrBetti_linear (obj R) d j (1 ⊗ₜ[ℤ] y)
  have hv (v : O Y.over) : tr Y.over N (left F * v) = tr L.over D ((ξ * A) * pull a v) := by
    rw [← htr, mul_assoc]
    exact (hleft F v).trans (trrBetti_linear_pair (obj L) D c i (sub_add_cancel _ _) _ _)
  have he := trrBetti_over_square D N E a b t l r hr hp (ξ * A) (left F) hv (B * η)
  let l' : obj W ⟶ obj L := ObjectProperty.homMk l
  let r' : obj W ⟶ obj R := ObjectProperty.homMk r
  have hm := trrBetti_matched (D + E) l' r' c d i j k
    (by unfold c d k; omega) x y z hz (pull l A * pull r B)
  have hy := trrBetti_linear_pair (obj R) (N + E) d j (sub_add_cancel _ _)
    (1 ⊗ₜ[ℤ] y) (pull b (left F) * B)
  rw [trrBetti_linear_comm] at hy
  change _ = F (right G)
  rw [← hleft F, hright G]
  refine hm.trans (Eq.trans ?_ hy.symm)
  simpa only [map_mul, mul_assoc] using! he

end HodgeAtoms
