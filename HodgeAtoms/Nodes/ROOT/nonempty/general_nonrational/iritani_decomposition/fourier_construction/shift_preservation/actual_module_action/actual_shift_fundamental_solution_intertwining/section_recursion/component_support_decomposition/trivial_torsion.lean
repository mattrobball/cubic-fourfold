module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import Mathlib.RingTheory.Localization.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition.coeff_algebraMap
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

/-- For a space with trivial torus action, the map from the Borel loop ring to its
homogeneous localization is injective: a loop class that vanishes after localization was
already zero. -/
theorem eq_zero_of_one_tmul_eq_zero_trivial {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (q : BorelLoopCohomologyRing Y ℂ)
    (hq : ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] q :
      LocalizedBorelLoopCohomology Y ℂ) = 0) :
    q = 0 := by
  classical
  by_contra hq0
  have hf2 : (TensorProduct.mk (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (BorelLoopCohomologyRing Y ℂ) 1) q =
      (TensorProduct.mk (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (BorelLoopCohomologyRing Y ℂ) 1) 0 := by
    rw [map_zero]; exact hq
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq
    (S := Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}) hf2
  rw [smul_zero] at hc
  have hc' : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) c.val * q = 0 := by
    have hcc := hc
    rw [Submonoid.smul_def, Algebra.smul_def] at hcc
    exact hcc
  obtain ⟨hc0, d', hd'⟩ := denominators_spec c.property
  set S' := algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) c.val with hS'def
  have hsupp : c.val.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hc0
    rw [show c.val = ∑ m ∈ c.val.support, MvPolynomial.monomial m (c.val.coeff m)
      from MvPolynomial.as_sum c.val, hne]
    simp
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image c.val.support (fun m => m false) hsupp
  have htot : ∀ m ∈ c.val.support, m false + m true = d' := by
    intro m hm
    have h := hd' (MvPolynomial.mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    rw [← h, Finsupp.sum_fintype m (fun i c => c) (fun i => rfl), Fintype.sum_bool, add_comm]
  have hcoeff_i0 : S'.coeff (m0 false) =
      (c.val.coeff m0) • (borelLambda Y ℂ) ^ (d' - m0 false) := by
    have hfilter : c.val.support.filter (fun m => m false = m0 false) = {m0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · exact Finset.mem_filter.mpr ⟨hm0, rfl⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        obtain ⟨hm_supp, hm_false⟩ := hm
        apply Finsupp.ext
        intro b
        cases b with
        | false => exact hm_false
        | true =>
          have h1 := htot m hm_supp
          have h2 := htot m0 hm0
          omega
    rw [hS'def, coeff_borelLoopAlgebraMap, hfilter, Finset.sum_singleton]
    have h2 := htot m0 hm0
    rw [show m0 true = d' - m0 false by omega]
  have hcoeff_gt : ∀ i, m0 false < i → S'.coeff i = 0 := by
    intro i hi
    rw [hS'def, coeff_borelLoopAlgebraMap]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_filter] at hm
    have hle := hmax m hm.1
    exfalso; omega
  have hmain : ((c.val.coeff m0) • (borelLambda Y ℂ) ^ (d' - m0 false)) *
      (q.coeff q.natDegree) = 0 := by
    have htop : (S' * q).coeff (m0 false + q.natDegree) =
        ((c.val.coeff m0) • (borelLambda Y ℂ) ^ (d' - m0 false)) * (q.coeff q.natDegree) := by
      rw [← hcoeff_i0, Polynomial.coeff_mul]
      apply Finset.sum_eq_single (m0 false, q.natDegree)
      · intro x hx hxne
        obtain ⟨i, j⟩ := x
        rw [Finset.mem_antidiagonal] at hx
        by_cases hi : i = m0 false
        · exfalso
          apply hxne
          have hj : j = q.natDegree := by omega
          simp [hi, hj]
        · by_cases higt : m0 false < i
          · rw [hcoeff_gt i higt, zero_mul]
          · have hjgt : q.natDegree < j := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, mul_zero]
      · intro hnotin
        exfalso
        apply hnotin
        rw [Finset.mem_antidiagonal]
    rw [hc'] at htop
    simpa using htop.symm
  have hc0m0 : c.val.coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have hpoly_ne : (Polynomial.C (c.val.coeff m0) * Polynomial.X ^ (d' - m0 false) :
      Polynomial ℂ) ≠ 0 := by
    intro hzero
    have hcc := congrArg (fun p : Polynomial ℂ => p.coeff (d' - m0 false)) hzero
    rw [Polynomial.coeff_C_mul_X_pow] at hcc
    simp only [ite_eq_left, Polynomial.coeff_zero] at hcc
    exact hc0m0 hcc
  have haeval : Polynomial.aeval (borelLambda Y ℂ)
        (Polynomial.C (c.val.coeff m0) * Polynomial.X ^ (d' - m0 false)) =
      (c.val.coeff m0) • (borelLambda Y ℂ) ^ (d' - m0 false) := by
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.smul_def]
  have heq : Polynomial.aeval (borelLambda Y ℂ)
        (Polynomial.C (c.val.coeff m0) * Polynomial.X ^ (d' - m0 false)) *
        (q.coeff q.natDegree) = 0 := by
    rw [haeval]; exact hmain
  have hlead : q.coeff q.natDegree = 0 :=
    borelLambda_aeval_mul_eq_zero Y htriv _ hpoly_ne _ heq
  exact (Polynomial.leadingCoeff_ne_zero.mpr hq0) hlead

end HodgeAtoms
