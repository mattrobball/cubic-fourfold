module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_flow.api
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import all HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import HodgeAtoms.Nodes.«def».qrr_flow.derivative_grr

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Pairing a twist coefficient recovers the corresponding evaluation cycle pairing. -/
theorem qrrFlowIndexPairing_coeff (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (j r : ℕ) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left :=
      (schemePower_projective_integral F n).1
    letI : IsLocallyNoetherian (schemePower F.over n).left :=
      (schemePower_projective_integral F n).2.1
    letI : IsProjective (schemePower F.over n).hom :=
      (schemePower_projective_integral F n).2.2.1
    letI : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F n).2.2.2.1
    qrrFlowIndexPairing F n β b a j (qrrFlowTwistingOperationTotal n β W hW V j |>.coeff r).val =
        (((LinearMap.applyₗ' ℂ) (projectiveCycleClassTotal (schemePower F.over n)
      (gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
      (qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r))).comp
      (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))))
      (externalCupProduct ℂ n (schemePowerProjTop F.over n) a) := by
  rfl

/-- Coefficient form of the differentiated twist under the evaluation pairing. -/
theorem qrrFlowIndexPairing_derivative (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (j r : ℕ) :
    ((r : ℂ) + 1) * qrrFlowIndexPairing F n β b a j
      ((qrrFlowTwistingOperationTotal n β W hW V j).coeff (r + 1)).val =
      ∑ k ∈ Finset.Icc 1 j, ∑ α : W,
        qrrFlowIndexPairing F n β b a j
          (PowerSeries.coeff k (flowTwistSeries n β W V α) *
            (qrrFlowTwistingOperationTotal n β W hW V (j-k)).coeff r).val := by
  classical
  let L : flowTwistAlgebra n β W V →+ ℂ :=
    { toFun := fun A => qrrFlowIndexPairing F n β b a j A.val
      map_zero' := (qrrFlowIndexPairing F n β b a j).map_zero
      map_add' := fun x y => (qrrFlowIndexPairing F n β b a j).map_add x.val y.val }
  have h := congrArg (fun p : Polynomial (flowTwistAlgebra n β W V) => p.coeff r)
    (derivative_flowTwistTFlow n β W hW V j)
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h
  rw [mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul] at h
  have e := congrArg L h
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_succ, map_sum] at e
  simp only [map_sum] at e
  rw [Finset.sum_comm]
  exact e

end HodgeAtoms
