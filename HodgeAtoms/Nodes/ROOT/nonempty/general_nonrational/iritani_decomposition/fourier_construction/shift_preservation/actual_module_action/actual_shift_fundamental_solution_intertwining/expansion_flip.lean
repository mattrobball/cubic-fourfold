module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace HodgeAtoms

/-- Negating the loop variable multiplies the coefficient of degree `j` by `(-1)^j`. -/
theorem borelLoopNegateZ_coeff (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (p : BorelLoopCohomologyRing Y ℂ) (j : ℕ) :
    (borelLoopNegateZ Y p).coeff j = ((-1 : ℂ) ^ j) • p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, smul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      borelLoopNegateZ_C, borelLoopNegateZ_X]
    have hnegX : (-Polynomial.X : BorelLoopCohomologyRing Y ℂ) =
        (-1 : ℂ) • Polynomial.X := by
      rw [neg_one_smul]
    rw [hnegX, smul_pow, Algebra.mul_smul_comm, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_smul]
    by_cases hjn : j = n
    · subst hjn
      rfl
    · rw [Polynomial.coeff_monomial_of_ne a hjn, smul_zero, smul_zero]

/-- Flipping the loop coordinate `z ↦ -z` sends a localized Borel expansion at infinity
with coefficients `a i` to an expansion with coefficients `(-1)^i • a i`. -/
theorem borelLoopExpansionAtInfinity_flip (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] {v : LocalizedBorelLoopCohomology Y ℂ}
    {a : ℤ → BorelCohomologyRing Y ℂ}
    (h : BorelLoopExpansionAtInfinity Y ℂ v a) :
    BorelLoopExpansionAtInfinity Y ℂ (localizedBorelLoopFlip Y v)
      (fun i : ℤ => ((-1 : ℂ) ^ i) • a i) := by
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ :=
    (borelLoopExpansionAtInfinity_iff Y ℂ v a).mp h
  let σ : MvPolynomial Bool ℂ →ₐ[ℂ] MvPolynomial Bool ℂ :=
    MvPolynomial.aeval (fun i : Bool => if i then MvPolynomial.X i else -MvPolynomial.X i)
  have hσ_false : σ (MvPolynomial.X false) = -MvPolynomial.X false := by
    simp [σ]
  have hσ_true : σ (MvPolynomial.X true) = MvPolynomial.X true := by
    simp [σ]
  have hσ_comp : σ.comp σ = AlgHom.id ℂ (MvPolynomial Bool ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    change σ (σ (MvPolynomial.X i)) = MvPolynomial.X i
    cases i
    · simp [hσ_false]
    · simp [hσ_true]
  have hσ_invol : ∀ x : MvPolynomial Bool ℂ, σ (σ x) = x := by
    intro x
    have hx := AlgHom.congr_fun hσ_comp x
    simpa using hx
  have hσ_ne {q : MvPolynomial Bool ℂ} (hq : q ≠ 0) : σ q ≠ 0 := by
    intro h0
    apply hq
    have hinv := hσ_invol q
    rw [h0, map_zero] at hinv
    exact hinv.symm
  have hσ_homog {q : MvPolynomial Bool ℂ} {n : ℕ} (hq : q.IsHomogeneous n) :
      (σ q).IsHomogeneous n := by
    change (MvPolynomial.eval₂ MvPolynomial.C
      (fun i : Bool => if i then MvPolynomial.X i else -MvPolynomial.X i) q).IsHomogeneous n
    refine (one_mul n) ▸ hq.eval₂ MvPolynomial.C _
      (MvPolynomial.isHomogeneous_C Bool) ?_
    intro i
    cases i
    · exact (MvPolynomial.isHomogeneous_X ℂ false).neg
    · exact MvPolynomial.isHomogeneous_X ℂ true
  have hs_mem : σ s.val ∈ Submonoid.closure
      {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} := by
    refine Submonoid.closure_induction
      (s := {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n})
      (motive := fun x _ => σ x ∈ Submonoid.closure
        {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n})
      ?_ ?_ ?_ s.property
    · intro q hq
      rcases hq with ⟨hq0, n, hn⟩
      exact Submonoid.subset_closure ⟨hσ_ne hq0, n, hσ_homog hn⟩
    · rw [map_one]
      exact Submonoid.one_mem _
    · intro x y _ _ hx hy
      rw [map_mul]
      exact Submonoid.mul_mem _ hx hy
  let t : Submonoid.closure
      {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    ⟨σ s.val, hs_mem⟩
  have ht_val : t.val = σ s.val := rfl
  have hmk_mul : ∀ r : Submonoid.closure
      {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n},
      Localization.mk (1 : MvPolynomial Bool ℂ) r *
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) r.val = 1 := by
    intro r
    rw [← Localization.mk_one_eq_algebraMap (x := r.val)]
    rw [Localization.mk_mul]
    simpa using Localization.mk_self r
  have hflip_den :
      homogeneousParameterNegateZ ℂ (Localization.mk (1 : MvPolynomial Bool ℂ) s) =
        Localization.mk (1 : MvPolynomial Bool ℂ) t := by
    have hmap := congrArg (homogeneousParameterNegateZ ℂ) (hmk_mul s)
    rw [map_mul, homogeneousParameterNegateZ_algebraMap, map_one] at hmap
    change homogeneousParameterNegateZ ℂ (Localization.mk 1 s) *
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) t.val = 1 at hmap
    have hmul_t := hmk_mul t
    calc homogeneousParameterNegateZ ℂ (Localization.mk 1 s)
        = homogeneousParameterNegateZ ℂ (Localization.mk 1 s) *
            (Localization.mk 1 t *
              algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) t.val) := by
          rw [hmul_t, mul_one]
      _ = (homogeneousParameterNegateZ ℂ (Localization.mk 1 s) *
              algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) t.val) *
            Localization.mk 1 t := by
          rw [mul_comm (Localization.mk 1 t), mul_assoc]
      _ = 1 * Localization.mk 1 t := by rw [hmap]
      _ = Localization.mk 1 t := one_mul _
  have hflip_v : localizedBorelLoopFlip Y v =
      Localization.mk (1 : MvPolynomial Bool ℂ) t ⊗ₜ[MvPolynomial Bool ℂ]
        borelLoopNegateZ Y p := by
    rw [hv, localizedBorelLoopFlip_tmul, hflip_den]
  let sAlpha : BorelLoopCohomologyRing Y ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s.val
  let tAlpha : BorelLoopCohomologyRing Y ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) t.val
  have htAlpha : tAlpha = borelLoopNegateZ Y sAlpha := by
    have hb : borelLoopNegateZ Y sAlpha =
        algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) (σ s.val) := by
      change borelLoopNegateZ Y
        (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s.val) = _
      rw [borelLoopNegateZ_algebraMap]
    rw [hb]
  have hcoeff_t : ∀ j : ℕ,
      tAlpha.coeff j = ((-1 : ℂ) ^ (j : ℤ)) • sAlpha.coeff j := by
    intro j
    have hc := borelLoopNegateZ_coeff Y sAlpha j
    rw [← htAlpha] at hc
    rw [hc, ← zpow_natCast (-1 : ℂ) j]
  let sign : ℤ → ℂ := fun k => (-1 : ℂ) ^ k
  have hsign_add {m n : ℤ} : sign (m + n) = sign m * sign n := by
    dsimp [sign]
    exact zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) m n
  have hsign_zero : sign 0 = 1 := by
    simp [sign]
  have hsign_ne (m : ℤ) : sign m ≠ 0 := by
    intro hzero
    have h1 := hsign_add (m := m) (n := -m)
    rw [add_neg_cancel, hsign_zero, hzero, zero_mul] at h1
    exact zero_ne_one h1.symm
  have hcancel (m : ℤ) {x : BorelCohomologyRing Y ℂ} (hx : sign m • x = 0) : x = 0 := by
    have h' := congrArg (fun y : BorelCohomologyRing Y ℂ => sign (-m) • y) hx
    simp only [smul_zero] at h'
    rw [smul_smul, ← hsign_add, neg_add_cancel, hsign_zero, one_smul] at h'
    exact h'
  have hsupp : tAlpha.support = sAlpha.support := by
    ext j
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, hcoeff_t j]
    constructor
    · intro h h0
      apply h
      rw [h0, smul_zero]
    · intro h hz
      apply h
      have hc_ne : ((-1 : ℂ) ^ (j : ℤ)) ≠ 0 := hsign_ne (j : ℤ)
      have h' := congrArg
        (fun y : BorelCohomologyRing Y ℂ => ((-1 : ℂ) ^ (j : ℤ))⁻¹ • y) hz
      simp only [smul_zero, smul_smul] at h'
      rw [inv_mul_cancel₀ hc_ne, one_smul] at h'
      exact h'
  have hconv' : ∀ i : ℤ,
      tAlpha.sum (fun j c => c * (((-1 : ℂ) ^ (i - (j : ℤ))) • a (i - (j : ℤ)))) =
        if 0 ≤ i then (borelLoopNegateZ Y p).coeff i.toNat else 0 := by
    intro i
    have hsign_sum (j : ℕ) :
        ((-1 : ℂ) ^ (j : ℤ)) * ((-1 : ℂ) ^ (i - (j : ℤ))) = (-1 : ℂ) ^ i := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      congr 1
      ring
    have hterm (j : ℕ) :
        (((-1 : ℂ) ^ (j : ℤ)) • sAlpha.coeff j) *
          (((-1 : ℂ) ^ (i - (j : ℤ))) • a (i - (j : ℤ))) =
        ((-1 : ℂ) ^ i) • (sAlpha.coeff j * a (i - (j : ℤ))) := by
      rw [smul_mul_smul_comm, hsign_sum j]
    rw [Polynomial.sum_def, hsupp]
    have hsum :
        (∑ j ∈ sAlpha.support,
          tAlpha.coeff j * (((-1 : ℂ) ^ (i - (j : ℤ))) • a (i - (j : ℤ)))) =
        ∑ j ∈ sAlpha.support,
          ((-1 : ℂ) ^ i) • (sAlpha.coeff j * a (i - (j : ℤ))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoeff_t j]
      exact hterm j
    rw [hsum, ← Finset.smul_sum]
    change ((-1 : ℂ) ^ i) • sAlpha.sum
        (fun j c => c * a (i - (j : ℤ))) = _
    rw [hconv i]
    by_cases hi : 0 ≤ i
    · rw [ite_eq_left hi, ite_eq_left hi, borelLoopNegateZ_coeff Y p i.toNat]
      have hp : ((-1 : ℂ) ^ i) = ((-1 : ℂ) ^ i.toNat) := by
        rw [← zpow_natCast (-1 : ℂ) i.toNat]
        exact congrArg (fun e : ℤ => (-1 : ℂ) ^ e) (Int.toNat_of_nonneg hi).symm
      rw [hp]
    · rw [ite_eq_right hi, ite_eq_right hi, smul_zero]
  have hinj_t : ∀ (b : ℤ → BorelCohomologyRing Y ℂ),
      (∃ M : ℤ, ∀ i > M, b i = 0) →
      (∀ i : ℤ, tAlpha.sum (fun j c => c * b (i - (j : ℤ))) = 0) →
      ∀ i : ℤ, b i = 0 := by
    intro b hb hconv_b i
    let c : ℤ → BorelCohomologyRing Y ℂ := fun k => sign (-k) • b k
    have hc_bound : ∃ M : ℤ, ∀ k > M, c k = 0 := by
      rcases hb with ⟨M, hM⟩
      refine ⟨M, fun k hk => ?_⟩
      dsimp [c]
      rw [hM k hk, smul_zero]
    have hconv_c : ∀ k : ℤ, sAlpha.sum (fun j d => d * c (k - (j : ℤ))) = 0 := by
      intro k
      apply hcancel k
      have hrel : sign k • sAlpha.sum (fun j d => d * c (k - (j : ℤ))) =
          tAlpha.sum (fun j d => d * b (k - (j : ℤ))) := by
        simp only [Polynomial.sum_def, hsupp]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hcoeff_t j]
        dsimp [c]
        calc sign k • (sAlpha.coeff j * (sign (-(k - (j : ℤ))) • b (k - (j : ℤ))))
            = sign k • (sign (-(k - (j : ℤ))) • (sAlpha.coeff j * b (k - (j : ℤ)))) := by
                rw [Algebra.mul_smul_comm]
          _ = (sign k * sign (-(k - (j : ℤ)))) • (sAlpha.coeff j * b (k - (j : ℤ))) := by
                rw [smul_smul]
          _ = sign (j : ℤ) • (sAlpha.coeff j * b (k - (j : ℤ))) := by
                rw [← hsign_add]
                congr 1
                ring
          _ = (sign (j : ℤ) • sAlpha.coeff j) * b (k - (j : ℤ)) := by
                rw [Algebra.smul_mul_assoc]
      rw [hrel]
      exact hconv_b k
    have hc_zero : ∀ k : ℤ, c k = 0 := hinj c hc_bound hconv_c
    have hb_eq : b i = sign i • c i := by
      dsimp [c]
      rw [smul_smul, ← hsign_add, show i + -i = 0 by ring, hsign_zero, one_smul]
    rw [hb_eq, hc_zero i, smul_zero]
  have hbound : ∃ M : ℤ, ∀ i > M, (((-1 : ℂ) ^ i) • a i) = 0 :=
    ⟨N, fun i hi => by rw [hN i hi, smul_zero]⟩
  refine (borelLoopExpansionAtInfinity_iff Y ℂ _ _).mpr ⟨hbound, ?_⟩
  exact ⟨t, borelLoopNegateZ Y p, hinj_t, hflip_v, hconv'⟩

end HodgeAtoms
