module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import HodgeAtoms.Nodes.«def».qrr_flow.index_pair.api
import HodgeAtoms.Nodes.«def».qrr_flow.unstable.api
import HodgeAtoms.Nodes.«def».qrr_flow.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
namespace HodgeAtoms
open Stack

/-- Extract a fixed homology class coefficient, including both truncations. -/
theorem qrrFlowFixedCoeff (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (r p : ℕ) :
    (((qrrFlowTwistedCorrelator F W hW V n b).1 β a).coeff r).coeff p =
      if p ≤ (gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat then
        qrrFlowIndexPairing F n β b a p ((qrrFlowTwistingOperationTotal n β W hW V p).coeff r).val
      else 0 := by
  classical
  rw [qrrFlowTwistedCorrelator_fst_expand]
  simp only [Polynomial.finsetSum_coeff]
  by_cases hp : p ≤ (gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat
  · rw [ite_eq_left hp, Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))]
    · rw [Finset.sum_eq_single r]
      · rw [qrrFlowIndexPairing_coeff]
        simp [Polynomial.coeff_monomial]
      · intro t _ ht
        simp [Polynomial.coeff_monomial, ht]
      · intro hr
        rw [← qrrFlowIndexPairing_coeff F n β b a hW V p r]
        simp [Polynomial.notMem_support_iff.mp hr]
    · intro t _ ht
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = r <;> simp [Polynomial.coeff_monomial, hi, ht]
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun i _ => ?_
    have ht' : t ≠ p := by
      rw [Finset.mem_range] at ht
      omega
    by_cases hi : i = r <;> simp [Polynomial.coeff_monomial, hi, ht']

/-- Coefficients of the numerical derivative are finite sums of paired single insertions. -/
theorem qrrFlowDerivativeCoeff (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (r p : ℕ) :
    ((Polynomial.derivative ((qrrFlowTwistedCorrelator F W hW V n b).2 d a)).coeff r).coeff p =
      ∑ α : W, ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        ∑ k ∈ Finset.Icc 1 p,
          if p ≤ (gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat then
            qrrFlowIndexPairing F n β b a p
              (PowerSeries.coeff k (flowTwistSeries n β W V α) *
                (qrrFlowTwistingOperationTotal n β W hW V (p-k)).coeff r).val
          else 0 := by
  classical
  rw [qrrFlowTwistedCorrelator_snd_apply_eq_sum, map_sum, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Polynomial.coeff_derivative, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul,
    Polynomial.coeff_smul, nsmul_eq_mul, Nat.cast_succ, qrrFlowFixedCoeff, Finset.sum_comm]
  split
  · exact qrrFlowIndexPairing_derivative F n β b a hW V p r
  · simp

end HodgeAtoms
