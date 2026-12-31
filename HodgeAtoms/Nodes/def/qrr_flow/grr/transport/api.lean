module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import HodgeAtoms.Nodes.«def».qrr_flow.derivative_grr
import HodgeAtoms.Nodes.«def».qrr_flow.api
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack SchemeEtaleZariski

variable {Y : SmoothProjectiveComplexVariety}
/-- Acting on a cycle, the next flow coefficient is determined by the single
index insertions on the preceding coefficient. -/
theorem qrrFlowGRRTwistRecurrence (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme)
    (r j : ℕ) (x : (DirectSum ℤ (fun m => rationalChowGroup (stableMapDMRealization Y n β).X m))) :
    ((r+1 : ℕ) : ℚ) • (((qrrFlowTwistingOperationTotal n β W hW V j).coeff (r+1)).val x) =
      ∑ α : W, ∑ k ∈ Finset.Icc 1 j,
        ((-1 : ℚ) ^ k * ((k-1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k) •
          stableMapIndexChernCharacterTotal n β
            ((normalChartEtaleModule Y.scheme).obj (V α).obj)
            (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V α)) k
            (((qrrFlowTwistingOperationTotal n β W hW V (j-k)).coeff r).val x) := by
  classical
  let L : flowTwistAlgebra n β W V →+ (DirectSum ℤ (fun m => rationalChowGroup (stableMapDMRealization Y n β).X m)) :=
    { toFun := fun A => A.val x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := congrArg (fun p : Polynomial (flowTwistAlgebra n β W V) => p.coeff r)
    (derivative_flowTwistTFlow n β W hW V j)
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h
  rw [mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul] at h
  have e := congrArg L h
  rw [map_nsmul, map_sum] at e
  rw [Nat.cast_smul_eq_nsmul ℚ]
  refine e.trans (Finset.sum_congr rfl fun α _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  rw [flowTwistSeries, PowerSeries.coeff_mk, ite_eq_right hk']
  rfl

/-- Linear maps intertwining the positive homogeneous index operations
intertwine every coefficient of the exponential twist. -/
theorem qrrFlowGRRTwistTransport (n p : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme)
    (T : (DirectSum ℤ (fun m => rationalChowGroup (stableMapDMRealization Y n β).X m)) →ₗ[ℚ] (DirectSum ℤ (fun m => rationalChowGroup (stableMapDMRealization Y p β).X m)))
    (h : ∀ (α : W) (k : ℕ), 0 < k → ∀ x,
      T (stableMapIndexChernCharacterTotal n β
        ((normalChartEtaleModule Y.scheme).obj (V α).obj)
        (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V α)) k x) =
      stableMapIndexChernCharacterTotal p β
        ((normalChartEtaleModule Y.scheme).obj (V α).obj)
        (zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V α)) k (T x))
    (r j : ℕ) (x : (DirectSum ℤ (fun m => rationalChowGroup (stableMapDMRealization Y n β).X m))) :
    T (((qrrFlowTwistingOperationTotal n β W hW V j).coeff r).val x) =
      ((qrrFlowTwistingOperationTotal p β W hW V j).coeff r).val (T x) := by
  classical
  induction r generalizing j with
  | zero =>
    rw [qrrFlowTwistingOperationTotal_coeff_zero, qrrFlowTwistingOperationTotal_coeff_zero]
    split
    · rfl
    · exact map_zero T
  | succ r ih =>
    apply smul_right_injective _ (show ((r+1 : ℕ) : ℚ) ≠ 0 by positivity)
    dsimp only
    rw [← map_smul T, qrrFlowGRRTwistRecurrence, qrrFlowGRRTwistRecurrence, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_smul, h α k (Finset.mem_Icc.mp hk).1, ih]

end HodgeAtoms
