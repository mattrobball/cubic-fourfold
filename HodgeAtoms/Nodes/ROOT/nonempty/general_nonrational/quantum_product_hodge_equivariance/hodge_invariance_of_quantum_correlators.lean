module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.weight_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.Order.WithTop
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.FiberBundle.Proper
public import TauCeti.Topology.FiberBundle.Separation

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped DirectSum Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The rational Poincaré pairing and each primary genus-zero correlator summed over a fixed
numerical curve class have complex scalar extensions invariant under the canonical Hodge circle. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators"]
theorem hodge_invariance_of_quantum_correlators (Y : SmoothProjectiveComplexVariety) :
    let N := TopologicalSpace.dim Y.over.left
    let X := ComplexPoint Y.over
    let T : TopCat.{0} := TopCat.of X
    letI : Smooth Y.over.hom :=
      SmoothOfRelativeDimension.smooth (n := N) (f := Y.over.hom)
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let HQ_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
    let HC_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let H := DirectSum ℕ HQ
    let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv
    let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv
    letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
    letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
    let b : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm).trans
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1.trans eULC)
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      (cochainModelComparison ℚ T j).symm.toLinearEquiv
    let rationalIntegration : H →ₗ[ℚ] ℚ :=
      (HodgeAtoms.rationalIntegration N Y.over).comp
        (DirectSum.congrLinearEquiv e_Q).toLinearMap
    let B_Q : H → H → ℚ := fun α β => rationalIntegration (α * β)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    (∃ B : LinearMap.BilinForm ℚ H,
      (∀ α β : H, B α β = B_Q α β) ∧
      ∃ D : RationalHodgeStructure H,
        (∀ p q : ℤ, D.piece (p, q) = (hodge p q).comap b.toLinearMap) ∧
        let B_C : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] H) :=
          LinearMap.BilinForm.baseChange ℂ B
        ∀ (z : Circle) (α β : ℂ ⊗[ℚ] H),
          B_C (D.complexWeightAction z α) (D.complexWeightAction z β) = B_C α β) ∧
    (∀ (D : RationalHodgeStructure H),
      (∀ p q : ℤ, D.piece (p, q) = (hodge p q).comap b.toLinearMap) →
      ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap),
        ∃ F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ,
          (∀ (α : Fin n → H), F α = (descendantCorrelators Y n (fun _ => 0)).2 d α) ∧
          let F_C := formStabilizerScalarExtension F ℂ
          ∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H),
            F_C (fun i => D.complexWeightAction z (v i)) = F_C v) := by
  refine ⟨poincare_pairing_hodge_circle_invariance (TopologicalSpace.dim Y.over.left) Y.over, ?_⟩
  intro D hD n d
  obtain ⟨D', hD', F, hFeq, hFinv⟩ :=
    descendantCorrelatorsHodgeInvariant Y n (fun _ => 0) d
  refine ⟨F, hFeq, ?_⟩
  intro F_C zc vc
  haveI : FiniteDimensional ℚ (⨁ (i : ℕ), ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) i).obj (Opposite.op (TopCat.of (ComplexPoint Y.over))))) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
  haveI : FiniteDimensional ℚ (⨁ (r : ℕ), ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :=
    Module.Finite.equiv (DirectSum.congrLinearEquiv fun k => (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv)
  have h1 := hFinv (Offline.hodgeGroupComplexCirclePointHom (⨁ (r : ℕ), ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) D' zc) vc
  -- weight_bridge gives pointwise equality; lift to multilinear map
  have h_eq : (fun i => D.complexWeightAction zc (vc i)) = (fun i => hodgeGroupComplexPointActionHom _ D' (Offline.hodgeGroupComplexCirclePointHom _ D' zc) (vc i)) := by
    funext i
    exact ((weight_bridge Y).2 D hD D' hD').2 zc (vc i)
  have h2 : F_C (fun i => D.complexWeightAction zc (vc i)) = F_C vc := by
    rw [h_eq]
    exact h1
  exact h2

end HodgeAtoms
