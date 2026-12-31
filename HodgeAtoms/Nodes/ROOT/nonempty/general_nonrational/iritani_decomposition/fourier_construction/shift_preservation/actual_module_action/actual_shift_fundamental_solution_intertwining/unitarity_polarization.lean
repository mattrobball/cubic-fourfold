module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Data.Finsupp.Antidiagonal
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public section

namespace HodgeAtoms

open Finset Finsupp

/-- Mark one occurrence of i in a split exponent by choosing its side. -/
theorem bulk_split_mark {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (m : I →₀ ℕ) (i : I) (F : (I →₀ ℕ) → (I →₀ ℕ) → R) :
    (m i + 1) • (∑ p ∈ antidiagonal (m + single i 1), F p.1 p.2) =
      ∑ p ∈ antidiagonal m, ((p.1 i + 1) • F (p.1 + single i 1) p.2 +
        (p.2 i + 1) • F p.1 (p.2 + single i 1)) := by
  rw [Finset.sum_add_distrib, ← Finsupp.sum_antidiagonal_add_single_nsmul_fst,
    ← Finsupp.sum_antidiagonal_add_single_nsmul_snd, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := congrArg (fun a : I →₀ ℕ => a i) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
  rw [← add_smul, h]

local notation "fac[" m "]" => Finsupp.prod m (fun _ n => Nat.factorial n)

/-- Forgetting the distinct labels of a squarefree exponent in a convolution
produces the factorial weight of the total exponent. -/
theorem bulk_split_polarization {I J R : Type*} [DecidableEq I] [DecidableEq J]
    [AddCommMonoid R] (e : J → I) (v : J →₀ ℕ) (hv : ∀ j, v j ≤ 1)
    (F : (I →₀ ℕ) → (I →₀ ℕ) → R) :
    (∑ p ∈ antidiagonal v,
      (fac[p.1.mapDomain e] * fac[p.2.mapDomain e]) • F (p.1.mapDomain e) (p.2.mapDomain e)) =
      fac[v.mapDomain e] • ∑ p ∈ antidiagonal (v.mapDomain e), F p.1 p.2 := by
  have step (m : I →₀ ℕ) (i : I) :
      fac[m + single i 1] = (m i + 1) * fac[m] := by
    simpa using Finsupp.prod_factorial_add_single (R := ℕ) m i
  induction v using Finsupp.induction_add_single_one generalizing F with
  | zero => simp
  | add_single_one j v ih =>
    have hz : v j = 0 := by
      have h := hv j
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    have hv' (a : J) : v a ≤ 1 := by
      have h := hv a
      rw [Finsupp.add_apply] at h
      omega
    have hs := bulk_split_mark v j (fun a b =>
      (fac[a.mapDomain e] * fac[b.mapDomain e]) • F (a.mapDomain e) (b.mapDomain e))
    rw [hz, zero_add, one_smul] at hs
    rw [hs, Finsupp.mapDomain_add, Finsupp.mapDomain_single, step, mul_comm, mul_smul,
      bulk_split_mark, ← ih hv' (fun a b =>
        (a (e j) + 1) • F (a + single (e j) 1) b +
        (b (e j) + 1) • F a (b + single (e j) 1))]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := congrArg (fun a : J →₀ ℕ => a j) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    simp only [Finsupp.add_apply, hz, Nat.add_eq_zero_iff] at h
    simp only [h.1, h.2, zero_add, one_mul, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, step, smul_add, ← mul_smul]
    congr 2
    · rw [mul_assoc, mul_comm (_ + 1)]
    · rw [mul_comm (_ + 1), ← mul_assoc]

end HodgeAtoms
