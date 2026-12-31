module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace HodgeAtoms

/-- Coefficients of a homogeneous element in a homogeneous basis over `C[λ]` occur only in the
matching degree: if `b` is a basis of Borel cohomology over polynomial scalars acting through
`borelLambda`, every basis vector is homogeneous of its stated degree, and `x` is homogeneous of
degree `n`, then a nonzero coefficient of `λ^k` in the `a`-coordinate of `x` forces
`degree a + 2k = n`. -/
@[blueprint "master_fourier_homogeneous_input_repr_degree"]
theorem borelBasis_repr_degree {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {N : ℕ} [Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ)]
    (hsmul : ∀ (p : Polynomial ℂ) (y : BorelCohomologyRing Y ℂ),
      p • y = Polynomial.aeval (borelLambda Y ℂ) p * y)
    (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing Y ℂ))
    (degree : Fin N → ℕ) (hbdeg : ∀ a k, k ≠ degree a → (b a) k = 0)
    (x : BorelCohomologyRing Y ℂ) (n : ℕ) (hx : ∀ k, k ≠ n → x k = 0)
    (a : Fin N) (k : ℕ) (hk : ((b.repr x) a).coeff k ≠ 0) :
    degree a + 2 * k = n := by
  have homog_mul_lambda : ∀ (d : ℕ) (y : BorelCohomologyRing Y ℂ),
      (∀ j, j ≠ d → y j = 0) → ∀ j, j ≠ d + 2 → (borelLambda Y ℂ * y) j = 0 := by
    intro d y hy j hj
    obtain ⟨c, hc⟩ := borelLambda_degree_two Y ℂ
    have hy_eq : y = DirectSum.of
        (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) d (y d) := by
      ext j'
      by_cases hj' : j' = d
      · subst hj'
        simp [DirectSum.of_eq_same]
      · rw [hy j' hj']
        exact (DirectSum.of_eq_of_ne (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) _ _ _ hj').symm
    rw [hc, hy_eq, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) _ _ _ (by omega)
  have homog_pow_mul : ∀ (a' : Fin N) (k' : ℕ) (j : ℕ), j ≠ degree a' + 2 * k' →
      (((borelLambda Y ℂ) ^ k' * b a') j) = 0 := by
    intro a' k'
    induction k' with
    | zero =>
      intro j hj
      simp only [pow_zero, one_mul]
      exact hbdeg a' j (by omega)
    | succ k' ih =>
      intro j hj
      have hstep : (borelLambda Y ℂ) ^ (k' + 1) * b a' =
          borelLambda Y ℂ * ((borelLambda Y ℂ) ^ k' * b a') := by
        rw [pow_succ', mul_assoc]
      rw [hstep]
      exact homog_mul_lambda (degree a' + 2 * k') _ ih j (by omega)
  have hexp : ∀ (p : Polynomial ℂ) (y : BorelCohomologyRing Y ℂ) (m : ℕ),
      ((p • y) m) = ∑ k' ∈ Finset.range (p.natDegree + 1),
        (p.coeff k') • (((borelLambda Y ℂ) ^ k' * y) m) := by
    intro p y m
    rw [hsmul, Polynomial.aeval_eq_sum_range, Finset.sum_mul, DFinsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro k' _
    rw [smul_mul_assoc, DFinsupp.smul_apply]
  by_contra hne
  have hxm : (x (degree a + 2 * k)) = 0 := hx _ hne
  have hcomp : (x (degree a + 2 * k)) =
      ∑ a' ∈ Finset.univ, ∑ k' ∈ Finset.range ((b.repr x a').natDegree + 1),
        ((b.repr x a').coeff k') • (((borelLambda Y ℂ) ^ k' * b a') (degree a + 2 * k)) := by
    conv_lhs => rw [← Module.Basis.sum_repr b x]
    rw [DFinsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro a' _
    exact hexp _ _ _
  have hcomp2 : (∑ a' ∈ Finset.univ, ∑ k' ∈ Finset.range ((b.repr x a').natDegree + 1),
        ((b.repr x a').coeff k') • (((borelLambda Y ℂ) ^ k' * b a') (degree a + 2 * k))) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.range (degree a + 2 * k + 1)).filter
          (fun p => degree p.1 + 2 * p.2 = degree a + 2 * k),
        ((b.repr x p.1).coeff p.2) • (((borelLambda Y ℂ) ^ p.2 * b p.1) (degree a + 2 * k)) := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a' _
    trans (∑ k' ∈ Finset.range (max ((b.repr x a').natDegree + 1) (degree a + 2 * k + 1)),
      ((b.repr x a').coeff k') • (((borelLambda Y ℂ) ^ k' * b a') (degree a + 2 * k)))
    · apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro k' _ hk'
      have hlt : (b.repr x a').natDegree < k' := by
        by_contra h
        exact hk' (Finset.mem_range.mpr (Nat.lt_succ.mpr (Nat.le_of_not_lt h)))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_smul]
    · calc (∑ k' ∈ Finset.range (max ((b.repr x a').natDegree + 1) (degree a + 2 * k + 1)),
            ((b.repr x a').coeff k') • (((borelLambda Y ℂ) ^ k' * b a') (degree a + 2 * k)))
          = ∑ k' ∈ Finset.range (max ((b.repr x a').natDegree + 1) (degree a + 2 * k + 1)),
              (if degree a' + 2 * k' = degree a + 2 * k then
                ((b.repr x a').coeff k') • (((borelLambda Y ℂ) ^ k' * b a') (degree a + 2 * k))
              else 0) := by
            apply Finset.sum_congr rfl
            intro k' _
            by_cases hdeg : degree a' + 2 * k' = degree a + 2 * k
            · rw [if_pos hdeg]
            · rw [if_neg hdeg, homog_pow_mul a' k' _ (by omega), smul_zero]
        _ = ∑ k' ∈ Finset.range (degree a + 2 * k + 1),
              (if degree a' + 2 * k' = degree a + 2 * k then
                ((b.repr x a').coeff k') • (((borelLambda Y ℂ) ^ k' * b a') (degree a + 2 * k))
              else 0) := by
            exact (Finset.sum_subset (Finset.range_mono (le_max_right _ _))
              (fun k' _ hnotin => by
                have hgt : degree a + 2 * k < k' := by
                  by_contra h
                  exact hnotin (Finset.mem_range.mpr (Nat.lt_succ.mpr (Nat.le_of_not_lt h)))
                rw [if_neg (by omega)])).symm
  set z : BorelCohomologyRing Y ℂ := ∑ p ∈ (Finset.univ ×ˢ
      Finset.range (degree a + 2 * k + 1)).filter
        (fun p => degree p.1 + 2 * p.2 = degree a + 2 * k),
      ((b.repr x p.1).coeff p.2) • ((borelLambda Y ℂ) ^ p.2 * b p.1) with hzdef
  have hzcomp : (x (degree a + 2 * k)) = (z (degree a + 2 * k)) := by
    rw [hcomp, hcomp2, hzdef, DFinsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [DFinsupp.smul_apply]
  have hz0 : z = 0 := by
    ext j
    simp only [DFinsupp.zero_apply]
    by_cases hj : j = degree a + 2 * k
    · subst hj
      exact hzcomp.symm.trans hxm
    · rw [hzdef, DFinsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro p hp
      rw [DFinsupp.smul_apply]
      have hdeg : degree p.1 + 2 * p.2 = degree a + 2 * k := (Finset.mem_filter.mp hp).2
      rw [homog_pow_mul p.1 p.2 j (by omega), smul_zero]
  have hzform : z = ∑ a' ∈ Finset.univ,
      (∑ k' ∈ Finset.range (degree a + 2 * k + 1),
        (if degree a' + 2 * k' = degree a + 2 * k then
          Polynomial.C ((b.repr x a').coeff k') * (Polynomial.X : Polynomial ℂ) ^ k'
        else 0)) • b a' := by
    rw [hzdef, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a' _
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k' _
    by_cases hdeg : degree a' + 2 * k' = degree a + 2 * k
    · rw [if_pos hdeg, if_pos hdeg, hsmul]
      simp [Algebra.smul_def, mul_assoc]
    · rw [if_neg hdeg, if_neg hdeg, zero_smul]
  have hreprz : (b.repr z) a =
      ∑ k' ∈ Finset.range (degree a + 2 * k + 1),
        (if degree a + 2 * k' = degree a + 2 * k then
          Polynomial.C ((b.repr x a).coeff k') * (Polynomial.X : Polynomial ℂ) ^ k'
        else 0) := by
    rw [hzform, Module.Basis.repr_sum_self]
  have hcoeffz : ((b.repr z) a).coeff k = ((b.repr x a).coeff k) := by
    rw [hreprz]
    calc ((∑ k' ∈ Finset.range (degree a + 2 * k + 1),
          (if degree a + 2 * k' = degree a + 2 * k then
            Polynomial.C ((b.repr x a).coeff k') * (Polynomial.X : Polynomial ℂ) ^ k'
          else 0)).coeff k)
        = ∑ k' ∈ Finset.range (degree a + 2 * k + 1),
            ((if degree a + 2 * k' = degree a + 2 * k then
              Polynomial.C ((b.repr x a).coeff k') * (Polynomial.X : Polynomial ℂ) ^ k'
            else 0).coeff k) := by
          rw [Polynomial.finsetSum_coeff]
      _ = ((if degree a + 2 * k = degree a + 2 * k then
            Polynomial.C ((b.repr x a).coeff k) * (Polynomial.X : Polynomial ℂ) ^ k
          else 0).coeff k) := by
          apply Finset.sum_eq_single k
          · intro k' _ hk'
            by_cases hdeg : degree a + 2 * k' = degree a + 2 * k
            · rw [if_pos hdeg, Polynomial.coeff_C_mul_X_pow, if_neg (fun hkk => hk' hkk.symm)]
            · rw [if_neg hdeg]
              simp
          · intro hknotin
            exact absurd (Finset.mem_range.mpr (by omega)) hknotin
      _ = ((b.repr x a).coeff k) := by
          rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  have hzero : ((b.repr x a).coeff k) = 0 := by
    rw [← hcoeffz, hz0]
    simp
  exact hk hzero

end HodgeAtoms
