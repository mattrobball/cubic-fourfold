module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "denominators" =>
  Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}

/-- The denominator `∏ (z - w λ)` used for the rationality clearing of part (1). -/
def linearFactorProduct (K : Finset ℂ) : MvPolynomial Bool ℂ :=
  ∏ w ∈ K, (MvPolynomial.X false - MvPolynomial.C w * MvPolynomial.X true)

/-- Each linear factor `z - w λ` is nonzero and homogeneous of degree one, hence lies in the
homogeneous denominator submonoid. -/
theorem linearFactor_mem_denominators (w : ℂ) :
    (MvPolynomial.X false - MvPolynomial.C w * MvPolynomial.X true : MvPolynomial Bool ℂ) ∈
      denominators := by
  have hmem : (MvPolynomial.X false - MvPolynomial.C w * MvPolynomial.X true :
      MvPolynomial Bool ℂ) ∈ {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
    refine ⟨?_, 1, ?_⟩
    · intro h
      have h1 := congrArg (MvPolynomial.eval (fun b : Bool => if b then (0 : ℂ) else (1 : ℂ))) h
      simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul] at h1
    · exact (MvPolynomial.isHomogeneous_X (R := ℂ) (σ := Bool) (i := false)).sub
        (MvPolynomial.isHomogeneous_C_mul_X w true)
  exact Submonoid.subset_closure hmem

/-- A finite product of linear factors `z - w λ` belongs to the homogeneous denominator
submonoid. -/
theorem linearFactorProduct_mem_denominators (K : Finset ℂ) :
    linearFactorProduct K ∈ denominators := by
  unfold linearFactorProduct
  exact Submonoid.prod_mem _ fun w _ => linearFactor_mem_denominators w

/-- A monic polynomial acts injectively by convolution on coefficient sequences vanishing above
some exponent. -/
theorem convolution_eq_zero_of_monic {A : Type*} [Semiring A]
    (P : Polynomial A) (hP : P.Monic) (b : ℤ → A)
    (hb : ∃ N : ℤ, ∀ i : ℤ, i > N → b i = 0)
    (h : ∀ i : ℤ, P.sum (fun j c => c * b (i - (j : ℤ))) = 0) (i : ℤ) : b i = 0 := by
  classical
  by_contra hi
  obtain ⟨N, hN⟩ := hb
  obtain ⟨M, hM, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => b z ≠ 0)
    ⟨N, fun z hz => by
      by_contra hlt
      exact hz (hN z (not_le.mp hlt))⟩ ⟨i, hi⟩
  have hs := h (M + (P.natDegree : ℤ))
  have hsum : P.sum (fun j c => c * b (M + (P.natDegree : ℤ) - (j : ℤ))) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * b (M + (P.natDegree : ℤ) - (j : ℤ)) :=
    Polynomial.sum_over_range P (fun _ => zero_mul _)
  rw [hsum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    add_sub_cancel_right] at hs
  · refine hM ?_
    have hcoeff : P.coeff P.natDegree = 1 := hP
    rw [hcoeff, one_mul] at hs
    exact hs
  · intro j hj
    have hjlt : j < P.natDegree := Finset.mem_range.mp hj
    have hz : b (M + (P.natDegree : ℤ) - (j : ℤ)) = 0 := by
      by_contra hne'
      have := hmax _ hne'
      omega
    rw [hz, mul_zero]

/-- The image of a linear factor `z - w λ` in the Borel loop polynomial ring is
`z - C(wλ)`. -/
theorem mapped_linearFactor (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (w : ℂ) :
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
      (MvPolynomial.X false - MvPolynomial.C w * MvPolynomial.X true) =
    Polynomial.X - Polynomial.C
      (algebraMap ℂ (BorelCohomologyRing Y ℂ) w * borelLambda Y ℂ) := by
  rw [map_sub, map_mul, borelLoopAlgebra_algebraMap_C,
    borelLoopAlgebra_algebraMap_X_false, borelLoopAlgebra_algebraMap_X_true,
    Polynomial.C_mul]

/-- The image of `∏ (z - w λ)` in the Borel loop polynomial ring is monic in `z`. -/
theorem linearFactorProduct_monic (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (K : Finset ℂ) :
    (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
      (linearFactorProduct K)).Monic := by
  classical
  have hmonic : ∀ K : Finset ℂ,
      (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (∏ w ∈ K, (MvPolynomial.X false - MvPolynomial.C w *
          MvPolynomial.X true : MvPolynomial Bool ℂ))).Monic := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty, map_one]
        exact Polynomial.monic_one
    | insert w K hw ih =>
        rw [Finset.prod_insert hw, map_mul]
        have hfactor : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
            (MvPolynomial.X false - MvPolynomial.C w * MvPolynomial.X true :
              MvPolynomial Bool ℂ)).Monic := by
          rw [mapped_linearFactor]
          exact Polynomial.monic_X_sub_C _
        exact hfactor.mul ih
  simpa [linearFactorProduct] using hmonic K

/-- If a monic homogeneous denominator clears a coefficient sequence supported at nonpositive
exponents on the negative part, then the sequence is the expansion at infinity of an explicit
localized Borel loop `mk 1 s ⊗ p`. -/
theorem borelLoopExpansionAtInfinity_of_monic_denominator
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (s : MvPolynomial Bool ℂ) (hs : s ∈ denominators)
    (hmonic : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s).Monic)
    (coeff : ℤ → BorelCohomologyRing Y ℂ)
    (hpos : ∀ i : ℤ, 0 < i → coeff i = 0)
    (hrec : ∀ i : ℤ, i < 0 →
      ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s).sum
        (fun j c => c * coeff (i - (j : ℤ)))) = 0) :
    ∃ (p : BorelLoopCohomologyRing Y ℂ),
      BorelLoopExpansionAtInfinity Y ℂ
        (Localization.mk 1 (⟨s, hs⟩ : denominators) ⊗ₜ[MvPolynomial Bool ℂ] p) coeff := by
  classical
  let P : BorelLoopCohomologyRing Y ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s
  let conv : ℤ → BorelCohomologyRing Y ℂ :=
    fun i => P.sum (fun j c => c * coeff (i - (j : ℤ)))
  have hconv_bdd : ∀ i : ℤ, (P.natDegree : ℤ) < i → conv i = 0 := by
    intro i hi
    have hzero : ∀ j ∈ P.support, P.coeff j * coeff (i - (j : ℤ)) = 0 := by
      intro j hj
      have hjle : j ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
      have hjle' : (j : ℤ) ≤ (P.natDegree : ℤ) := by exact_mod_cast hjle
      have hposi : 0 < i - (j : ℤ) := by omega
      rw [hpos _ hposi, mul_zero]
    calc conv i = ∑ j ∈ P.support, P.coeff j * coeff (i - (j : ℤ)) := rfl
      _ = 0 := Finset.sum_eq_zero hzero
  let p : BorelLoopCohomologyRing Y ℂ :=
    ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.monomial n (conv (n : ℤ))
  have hp_coeff : ∀ n : ℕ,
      p.coeff n = if n ≤ P.natDegree then conv (n : ℤ) else 0 := by
    intro n
    unfold p
    change (Polynomial.lcoeff (BorelCohomologyRing Y ℂ) n)
      (∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial m (conv (m : ℤ))) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hn : n ≤ P.natDegree
    · rw [ite_eq_left hn]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hne
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
    · rw [ite_eq_right hn]
      rw [Finset.sum_eq_zero]
      · intro b hb
        have hbne : b ≠ n := by
          intro h
          subst h
          exact hn (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
        simp [hbne]
  have hp_eq : ∀ i : ℤ, conv i = if 0 ≤ i then p.coeff i.toNat else 0 := by
    intro i
    by_cases hi : 0 ≤ i
    · rw [ite_eq_left hi]
      have hpc := hp_coeff i.toNat
      by_cases hle : i.toNat ≤ P.natDegree
      · rw [ite_eq_left hle] at hpc
        have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
        rw [hcast] at hpc
        exact hpc.symm
      · rw [ite_eq_right hle] at hpc
        have hlt : P.natDegree < i.toNat := Nat.lt_of_not_le hle
        have hci : conv i = 0 := by
          apply hconv_bdd
          have hlt' : (P.natDegree : ℤ) < (i.toNat : ℤ) := by exact_mod_cast hlt
          rwa [Int.toNat_of_nonneg hi] at hlt'
        rw [hpc, hci]
    · rw [ite_eq_right hi]
      exact hrec i (not_le.mp hi)
  refine ⟨p, ?_⟩
  refine (borelLoopExpansionAtInfinity_iff Y ℂ
    (Localization.mk 1 (⟨s, hs⟩ : denominators) ⊗ₜ[MvPolynomial Bool ℂ] p) coeff).mpr ?_
  refine ⟨⟨0, fun i hi => hpos i hi⟩, ⟨s, hs⟩, p, ?_, rfl, ?_⟩
  · intro b hb h0
    exact convolution_eq_zero_of_monic P hmonic b hb h0
  · intro i
    exact hp_eq i

/-- If a finite set of complex numbers `w` gives the linear-factor denominator
`∏ (z - w λ)`, and the coefficient sequence is supported at nonpositive exponents and annihilated
on the negative part by convolution with this denominator, then it is the expansion at infinity
of a localized Borel loop represented with that denominator. -/
theorem borelLoopExpansionAtInfinity_of_linear_factors
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (K : Finset ℂ) (coeff : ℤ → BorelCohomologyRing Y ℂ)
    (hpos : ∀ i : ℤ, 0 < i → coeff i = 0)
    (hrec : ∀ i : ℤ, i < 0 →
      ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (linearFactorProduct K)).sum (fun j c => c * coeff (i - (j : ℤ)))) = 0) :
    ∃ (p : BorelLoopCohomologyRing Y ℂ),
      BorelLoopExpansionAtInfinity Y ℂ
        (Localization.mk 1 (⟨linearFactorProduct K,
          linearFactorProduct_mem_denominators K⟩ : denominators) ⊗ₜ[MvPolynomial Bool ℂ] p)
        coeff :=
  borelLoopExpansionAtInfinity_of_monic_denominator Y _ _
    (linearFactorProduct_monic Y K) coeff hpos hrec

end HodgeAtoms
