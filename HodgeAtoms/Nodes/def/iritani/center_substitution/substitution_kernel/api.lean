module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import all HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel

public section

open scoped Classical

namespace HodgeAtoms

universe u

variable (D : CenterSubstitutionData.{u})

/-- The coefficients of the substitution kernel. -/
theorem CenterSubstitutionData.substitutionKernel_ker_ite
    (p : (D.ZG × ℤ) × (D.B →₀ ℕ)) (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    D.substitutionKernel.ker p q =
      if q.1.2 = D.rd p.1.1 + p.1.2 - p.2.sum (fun b n => (n : ℤ) * D.kOf b) then
        D.kappa p.1.1 p.2 (q.1.1, q.2) else 0 := by
  rfl

/-- The sources of an admissible exponent under the substitution kernel. -/
theorem CenterSubstitutionData.mem_substitutionKernel_src {q : (D.Lam × ℤ) × (D.BW →₀ ℕ)}
    (hq : q ∈ D.targetTwist.K ∧ D.targetTwist.good q) (p : (D.ZG × ℤ) × (D.B →₀ ℕ)) :
    p ∈ D.substitutionKernel.src q ↔ (p.1.1 ∈ D.DZc ∧ 0 ≤ p.1.2) ∧
      (∀ b, Odd (D.labelDegree b) → p.2 b ≤ 1) ∧ D.substitutionKernel.ker p q ≠ 0 :=
  (D.mem_src_iff hq).trans (and_congr ((D.sourceTwist_mem p).trans mem_ndCone)
    (and_congr (D.sourceTwist_good p) Iff.rfl))

/-- The weight of a source exponent. -/
theorem CenterSubstitutionData.sourceWeight_def (p : (D.ZG × ℤ) × (D.B →₀ ℕ)) :
    D.sourceWeight p =
      D.wtZ p.1.1 - 2 * p.1.2 + p.2.sum (fun b n => (n : ℤ) * D.wB b) := by
  rfl

/-- The weight of a target exponent. -/
theorem CenterSubstitutionData.targetWeight_def (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    D.targetWeight q =
      D.degLam q.1.1 - 2 * q.1.2 + q.2.sum (fun a n => (n : ℤ) * D.θW a) := by
  rfl

/-- The constant term and the pure powers of the target cone. -/
theorem CenterSubstitutionData.zero_mem_targetTwist_iff (k : ℤ) :
    (((0 : D.Lam), k), (0 : D.BW →₀ ℕ)) ∈ D.targetTwist.K ↔ 0 ≤ k := by
  rw [D.targetTwist_mem, mem_targetCone]
  constructor
  · intro h
    have h0 := bound_zero (a := D.a) (kOf := D.kOf) (rd := D.rd) (coord := D.coord)
      (push := D.push) (DZc := D.DZc) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
    have h2 := h.2
    rw [show (((0 : D.Lam)), (0 : D.BW →₀ ℕ)) = 0 from rfl, h0] at h2
    simpa using h2
  · intro h
    exact ⟨D.Eff.zero_mem, le_trans (neg_nonpos.mpr (Int.natCast_nonneg _)) h⟩

/-- The kernel coefficients as coefficients of the substituted monomials. -/
theorem CenterSubstitutionData.kappa_def (dZ : D.ZG) (e : D.B →₀ ℕ) (p : D.Lam × (D.BW →₀ ℕ)) :
    D.kappa dZ e p = (D.pushSeries dZ * superMonomial D.alpha e).coeff p := by
  rfl

/-- The coefficients of the input series of a letter. -/
theorem CenterSubstitutionData.alphaCoeff_def (b : D.B) (s : D.Lam × (D.BW →₀ ℕ)) :
    D.alphaCoeff b s = ∑ d ∈ (D.hfincoord s.1).toFinset, D.a b d s.2 := by
  rfl

/-- The input series of a letter has no constant term. -/
theorem CenterSubstitutionData.alpha_coeff_zero (b : D.B) : (D.alpha b).coeff 0 = 0 := by
  rw [D.alpha_coeff]
  refine ite_eq_right_iff.mpr fun _ => ?_
  rw [D.alphaCoeff_def]
  refine Finset.sum_eq_zero fun d hd => ?_
  have h : D.coord d = 0 := (D.hfincoord _).mem_toFinset.mp hd
  rw [D.hcoordInj d h]
  exact D.ha00 b

/-- The pushed monomial of an effective class of the center. -/
theorem CenterSubstitutionData.pushSeries_coeff_of_mem {dZ : D.ZG} (h : dZ ∈ D.DZc)
    (s : D.Lam × (D.BW →₀ ℕ)) :
    (D.pushSeries dZ).coeff s = if s = (D.push dZ, 0) then 1 else 0 := by
  rw [D.pushSeries_coeff]
  by_cases hs : s = (D.push dZ, 0)
  · refine ite_eq_left ⟨(D.inputTwist_mem s).mpr ?_, (D.inputTwist_good s).mpr ?_⟩
    · rw [hs]
      exact mem_effMonomialCone.mpr (D.hpushEff dZ h)
    · intro j _
      rw [hs]
      exact Nat.zero_le 1
  · rw [ite_eq_right hs, ite_self]

end HodgeAtoms
