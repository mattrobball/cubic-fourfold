module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.real_invariance.complex_weight_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.real_invariance.weight_orthogonal_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.real_invariance.complex_to_real_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Given the bilinear form and the Hodge structure, the real pairing is circle invariant. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.real_invariance"]
theorem real_invariance
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let X := ComplexPoint Y
    let T : TopCat.{0} := TopCat.of X
    letI : Smooth Y.hom :=
      SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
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
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
    letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
    let b : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm).trans
        ((smoothProjectiveTotalBettiCoefficientComparison Y).1.trans eULC)
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      (cochainModelComparison ℚ T j).symm.toLinearEquiv
    let rationalIntegration : H →ₗ[ℚ] ℚ :=
      (HodgeAtoms.rationalIntegration N Y).comp (DirectSum.congrLinearEquiv e_Q).toLinearMap
    let B_Q : H → H → ℚ := fun α β => rationalIntegration (α * β)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    ∀ (B_Q_form : LinearMap.BilinForm ℚ H),
      (∀ α β : H, B_Q_form α β = B_Q α β) →
      ∀ (D : RationalHodgeStructure H),
        (∀ p q : ℤ, D.piece (p, q) = (hodge p q).comap b.toLinearMap) →
        let B_R : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] H) :=
          LinearMap.BilinForm.baseChange ℝ B_Q_form
        let h_Y : Circle →* ((ℝ ⊗[ℚ] H) ≃ₗ[ℝ] (ℝ ⊗[ℚ] H)) :=
          CircleAction.circle_action D
        ∀ (z : Circle) (x y : ℝ ⊗[ℚ] H),
          B_R (h_Y z x) (h_Y z y) = B_R x y := by
  intro X T HQ HC HQ_ulift HC_ulift H eULQ eULC b e_Q rationalIntegration B_Q hodge B_Q_form hB
    D hpieces B_R h_Y z x y
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
  letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
  letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
  have horthC := complex_weight_orthogonality N Y B_Q_form hB D hpieces
  have hCinv : ∀ (z' : Circle) (α β : ℂ ⊗[ℚ] H),
      LinearMap.BilinForm.baseChange ℂ B_Q_form (D.complexWeightAction z' α)
        (D.complexWeightAction z' β) =
        LinearMap.BilinForm.baseChange ℂ B_Q_form α β :=
    fun z' α β => weight_orthogonal_invariance D (LinearMap.BilinForm.baseChange ℂ B_Q_form) horthC z' α β
  exact complex_to_real_invariance B_Q_form D hCinv z x y

end HodgeAtoms
