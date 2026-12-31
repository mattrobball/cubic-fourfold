module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.laurent_z_poly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.recursion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.Coeff

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The coefficients of `z` in a graded Laurent completion: multiplication by `z` shifts the
`z`-degree by one. -/
theorem laurentCoefficient_z_mul {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (j : ℕ) (k : ℤ)
    (x : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
        (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X) * x) =
      if 1 ≤ j then
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 (j - 1) k x
      else 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have h := coefficient_polynomialMap_monomial_mul_general hdegA laur.presentation 1 0 j k x
  have hX : (LaurentPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 1) *
      LaurentPolynomial.T (0 : ℤ)) = LaurentPolynomial.C Polynomial.X := by simp
  rw [hX, sub_zero] at h
  exact h

/-- `laurentZPoly` is additive in the element. -/
theorem laurentZPoly_sub {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (x y : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laurentZPoly hdegA laur n (x - y) =
      laurentZPoly hdegA laur n x - laurentZPoly hdegA laur n y := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  ext a
  rw [Polynomial.coeff_sub, laurentZPoly_coeff, laurentZPoly_coeff, laurentZPoly_coeff]
  exact map_sub _ _ _

/-- The `z`-polynomial at Laurent exponent `n` of a product of two elements with
nonnegative Laurent exponents is the convolution of the `z`-polynomials. -/
theorem laurentZPoly_mul_eq_sum {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (x y : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (∀ (j : ℕ) (k : ℤ), k < 0 →
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k x = 0) →
    (∀ (j : ℕ) (k : ℤ), k < 0 →
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k y = 0) →
    ∀ n : ℕ,
      laurentZPoly hdegA laur (n : ℤ) (x * y) =
        ∑ k ∈ Finset.range (n + 1),
          laurentZPoly hdegA laur (k : ℤ) x *
            laurentZPoly hdegA laur ((n - k : ℕ) : ℤ) y := by
  intro hx hy n
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let c := LaurentCompletionPresentation.coefficient laur.2.2.2.2
  have hfun : ∀ a : ℤ, a < 0 ∨ (n : ℤ) < a →
      ∀ j : ℕ, (∑ q ∈ Finset.antidiagonal j, c q.1 a x * c q.2 ((n : ℤ) - a) y) = 0 := by
    intro a ha j
    apply Finset.sum_eq_zero
    intro q _
    rcases ha with hlt | hgt
    · rw [hx q.1 a hlt, zero_mul]
    · have hlt : (n : ℤ) - a < 0 := by omega
      rw [hy q.2 ((n : ℤ) - a) hlt, mul_zero]
  ext j
  rw [Polynomial.finsetSum_coeff]
  rw [laurentZPoly_coeff]
  rw [(laurentCoefficient_mul degA laur x y j (n : ℤ)).2]
  let F : ℤ → ℂ := fun a =>
    ∑ q ∈ Finset.antidiagonal j, c q.1 a x * c q.2 ((n : ℤ) - a) y
  have hsupp : Function.support F ⊆ ↑(Finset.Icc (0 : ℤ) (n : ℤ)) := by
    intro a ha
    simp only [Function.mem_support, F] at ha
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_contra h
    push_neg at h
    have hzero : F a = 0 := by
      rcases lt_or_ge a 0 with hneg | hge
      · exact hfun a (Or.inl hneg) j
      · exact hfun a (Or.inr (h (by omega))) j
    exact ha hzero
  rw [finsum_eq_sum_of_support_subset F hsupp]
  have hbij : (∑ a ∈ Finset.Icc (0 : ℤ) (n : ℤ), F a) =
      ∑ k ∈ Finset.range (n + 1), F (k : ℤ) := by
    symm
    refine Finset.sum_bij (fun k _ => (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc]
      have hk' := Finset.mem_range.mp hk
      exact ⟨Nat.cast_nonneg k, by omega⟩
    · intro a _ b _ hab
      exact Nat.cast_injective hab
    · intro a ha
      rw [Finset.mem_Icc] at ha
      refine ⟨a.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · exact Int.toNat_of_nonneg ha.1
    · intro k _
      rfl
  rw [hbij]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnk : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
  dsimp only [F]
  rw [hnk, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [laurentZPoly_coeff, laurentZPoly_coeff]

/-- The `z`-polynomial of `z * x` is `X *` the `z`-polynomial of `x`. -/
theorem laurentZPoly_z_mul {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (x : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laurentZPoly hdegA laur n
        (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X) * x) =
      Polynomial.X * laurentZPoly hdegA laur n x := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  ext j
  rw [laurentZPoly_coeff, laurentCoefficient_z_mul hdegA laur j n x]
  cases j with
  | zero => simp
  | succ j =>
    have h1 : 1 ≤ j + 1 := by omega
    simp only [Nat.succ_eq_add_one, h1, if_true, Nat.add_sub_cancel]
    rw [Polynomial.coeff_X_mul, laurentZPoly_coeff]

/-- `laurentZPoly` is additive over finite sums. -/
theorem laurentZPoly_sum {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) {β : Type*} (s : Finset β)
    (f : β → laur.1) (n : ℤ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laurentZPoly hdegA laur n (∑ i ∈ s, f i) =
      ∑ i ∈ s, laurentZPoly hdegA laur n (f i) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  induction s using Finset.induction_on with
  | empty =>
      ext j
      simp [laurentZPoly_coeff]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentZPoly_add, ih]

/-- The leading coefficient of `laurentZPoly` converted to a polynomial scalar. -/
theorem laurentZPoly_eq_C_mul_of_coeff {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (n : ℤ) (x : laur.1) (c0 : ℂ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (∀ (j : ℕ), LaurentCompletionPresentation.coefficient laur.2.2.2.2 j n x =
      if j = 0 then c0 else 0) →
    laurentZPoly hdegA laur n x = Polynomial.C c0 := by
  intro h
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  ext j
  rw [laurentZPoly_coeff, h j]
  by_cases hj : j = 0
  · subst hj
    simp [Polynomial.coeff_C]
  · simp [hj, Polynomial.coeff_C]

/-- Matrix recursion from a horizontal equation over a graded Laurent completion:
if `E` has nonnegative Laurent exponents, its constant Laurent coefficient is the identity
`z`-polynomial matrix, `C` has nonnegative Laurent exponents, the equation
`z D + C E - E C = 0` holds with `D` having coefficients `w0 * n` times those of `E`, and
the constant Laurent coefficient of `C` is nilpotent as a polynomial matrix, then `E = 1`. -/
theorem laurentMatrix_recursion_identity {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (E C Dm : Matrix ι ι laur.1) (w0 : ℂ) (hw0 : w0 ≠ 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    (∀ (p q : ι) (j : ℕ) (k : ℤ), k < 0 →
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (E p q) = 0) →
    (∀ (p q : ι) (j : ℕ) (k : ℤ), k < 0 →
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (C p q) = 0) →
    (∀ (p q : ι) (j : ℕ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 j 0 (E p q) =
        if p = q ∧ j = 0 then 1 else 0) →
    (∀ (p q : ι) (j : ℕ) (n : ℤ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 j n (Dm p q) =
        ((w0 * (n : ℂ) : ℂ) * LaurentCompletionPresentation.coefficient
          laur.2.2.2.2 j n (E p q))) →
    (∀ (p q : ι),
      laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X) * Dm p q +
        (C * E) p q - (E * C) p q = 0) →
    IsNilpotent (Matrix.of fun p q : ι =>
      laurentZPoly hdegA laur (0 : ℤ) (C p q)) →
    E = 1 := by
  intro hE_nonneg hC_nonneg hE_zero hD hEq hN0
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let zR : laur.1 :=
    laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)
  let Fn : ℕ → Matrix ι ι (Polynomial ℂ) := fun n =>
    Matrix.of fun p q => laurentZPoly hdegA laur (n : ℤ) (E p q)
  let Cp : ℕ → Matrix ι ι (Polynomial ℂ) := fun n =>
    Matrix.of fun p q => laurentZPoly hdegA laur (n : ℤ) (C p q)
  let Nn : ℕ → Matrix ι ι (Polynomial ℂ) := fun n =>
    (Polynomial.C (w0⁻¹)) • Cp n
  have hFn0 : Fn 0 = 1 := by
    have h := laurentZPoly_order_zero_eq_one hdegA laur ι E hE_zero
    funext p q
    have hq : laurentZPoly hdegA laur (0 : ℤ) (E p q) =
        (1 : Matrix ι ι (Polynomial ℂ)) p q := congrFun (congrFun h p) q
    simpa [Fn, Matrix.of_apply] using hq
  have hN0nil : IsNilpotent (Nn 0) := by
    obtain ⟨m, hm⟩ := hN0
    refine ⟨m, ?_⟩
    have hscalar : ∀ (t : ℕ),
        (((Polynomial.C (w0⁻¹)) • Cp 0) ^ t) =
          ((Polynomial.C (w0⁻¹)) ^ t) • (Cp 0 ^ t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [pow_succ, pow_succ]
    change ((Polynomial.C (w0⁻¹)) • Cp 0) ^ m = 0
    have hCp : Cp 0 = Matrix.of fun p q =>
        laurentZPoly hdegA laur (0 : ℤ) (C p q) := rfl
    rw [hscalar m, hCp, hm, smul_zero]
  have hzD : ∀ (n : ℕ) (p q : ι),
      laurentZPoly hdegA laur (n : ℤ) (zR * Dm p q) =
        (Polynomial.C (w0 * (n : ℂ)) * Polynomial.X) * Fn n p q := by
    intro n p q
    rw [laurentZPoly_z_mul hdegA laur (n : ℤ) (Dm p q)]
    have hDp : laurentZPoly hdegA laur (n : ℤ) (Dm p q) =
        Polynomial.C (w0 * (n : ℂ)) * Fn n p q := by
      ext j
      simp only [Fn, Matrix.of_apply]
      rw [laurentZPoly_coeff, hD p q j (n : ℤ), Polynomial.coeff_C_mul,
        laurentZPoly_coeff]
      push_cast
      ring
    rw [hDp]
    ring
  have hrecpoly : ∀ (n : ℕ) (p q : ι),
      (Polynomial.C (w0 * (n : ℂ)) * Polynomial.X) * Fn n p q +
        ∑ k ∈ Finset.range (n + 1),
          ((Cp k * Fn (n - k) - Fn (n - k) * Cp k) p q) = 0 := by
    intro n p q
    have h0 := congrArg (fun x : laur.1 => laurentZPoly hdegA laur (n : ℤ) x)
      (hEq p q)
    have hzero : laurentZPoly hdegA laur (n : ℤ) (0 : laur.1) = 0 := by
      ext j
      simp [laurentZPoly_coeff]
    rw [hzero, laurentZPoly_sub, laurentZPoly_add] at h0
    have hCE : laurentZPoly hdegA laur (n : ℤ) ((C * E) p q) =
        ∑ k ∈ Finset.range (n + 1), (Cp k * Fn (n - k)) p q := by
      rw [Matrix.mul_apply, laurentZPoly_sum]
      have hstep : ∀ r : ι,
          laurentZPoly hdegA laur (n : ℤ) (C p r * E r q) =
            ∑ k ∈ Finset.range (n + 1), Cp k p r * Fn (n - k) r q := by
        intro r
        exact laurentZPoly_mul_eq_sum hdegA laur (C p r) (E r q)
          (fun j k hk => hC_nonneg p r j k hk)
          (fun j k hk => hE_nonneg r q j k hk) n
      simp_rw [hstep]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_apply]
    have hEC : laurentZPoly hdegA laur (n : ℤ) ((E * C) p q) =
        ∑ k ∈ Finset.range (n + 1), (Fn (n - k) * Cp k) p q := by
      rw [Matrix.mul_apply, laurentZPoly_sum]
      have hstep : ∀ r : ι,
          laurentZPoly hdegA laur (n : ℤ) (E p r * C r q) =
            ∑ k ∈ Finset.range (n + 1), Fn k p r * Cp (n - k) r q := by
        intro r
        exact laurentZPoly_mul_eq_sum hdegA laur (E p r) (C r q)
          (fun j k hk => hE_nonneg p r j k hk)
          (fun j k hk => hC_nonneg r q j k hk) n
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨n - k, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · omega
      · intro k hk
        rw [Finset.mem_range] at hk
        have hnk : n - (n - k) = k := by omega
        rw [hnk, Matrix.mul_apply]
    rw [hzD, hCE, hEC] at h0
    rw [add_sub_assoc] at h0
    rw [← Finset.sum_sub_distrib] at h0
    simpa only [Matrix.sub_apply] using h0
  have hrecRaw : ∀ n : ℕ,
      (Polynomial.C (w0 * (n : ℂ)) * Polynomial.X) • Fn n +
        ∑ k ∈ Finset.range (n + 1),
          (Cp k * Fn (n - k) - Fn (n - k) * Cp k) = 0 := by
    intro n
    funext p q
    have hp := hrecpoly n p q
    simpa only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul] using hp
  have hrecN : ∀ n : ℕ,
      ((n : Polynomial ℂ) * Polynomial.X) • Fn n +
        ∑ k ∈ Finset.range (n + 1),
          (Nn k * Fn (n - k) - Fn (n - k) * Nn k) = 0 := by
    intro n
    have hscalar : (Polynomial.C (w0⁻¹) : Polynomial ℂ) *
        Polynomial.C (w0 * (n : ℂ)) = (n : Polynomial ℂ) := by
      rw [← Polynomial.C_mul]
      have hw : w0⁻¹ * (w0 * (n : ℂ)) = (n : ℂ) := by
        field_simp [hw0]
      rw [hw, Polynomial.C_eq_natCast]
    have hA : (Polynomial.C (w0⁻¹)) •
        ((Polynomial.C (w0 * (n : ℂ)) * Polynomial.X) • Fn n) =
        ((n : Polynomial ℂ) * Polynomial.X) • Fn n := by
      rw [smul_smul, ← mul_assoc, hscalar]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Nn k * Fn (n - k) - Fn (n - k) * Nn k) =
          (Polynomial.C (w0⁻¹)) •
            (Cp k * Fn (n - k) - Fn (n - k) * Cp k) := by
      intro k _
      simp only [Nn]
      rw [smul_sub, Matrix.smul_mul, Matrix.mul_smul]
    calc
      ((n : Polynomial ℂ) * Polynomial.X) • Fn n +
          ∑ k ∈ Finset.range (n + 1),
            (Nn k * Fn (n - k) - Fn (n - k) * Nn k)
        = (Polynomial.C (w0⁻¹)) •
            ((Polynomial.C (w0 * (n : ℂ)) * Polynomial.X) • Fn n) +
          ∑ k ∈ Finset.range (n + 1),
            (Polynomial.C (w0⁻¹)) •
              (Cp k * Fn (n - k) - Fn (n - k) * Cp k) := by
            rw [hA]
            congr 1
            exact Finset.sum_congr rfl hterm
      _ = (Polynomial.C (w0⁻¹)) •
            ((Polynomial.C (w0 * (n : ℂ)) * Polynomial.X) • Fn n +
              ∑ k ∈ Finset.range (n + 1),
                (Cp k * Fn (n - k) - Fn (n - k) * Cp k)) := by
            rw [smul_add, Finset.smul_sum]
      _ = 0 := by rw [hrecRaw n, smul_zero]
  have hIcc : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (Nn k * Fn (n - k) - Fn (n - k) * Nn k) =
        ∑ k ∈ Finset.range n,
          (Nn (k + 1) * Fn (n - (k + 1)) - Fn (n - (k + 1)) * Nn (k + 1)) := by
    intro n
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]
  have hrec : ∀ n : ℕ,
      (Matrix.diagonal (0 : ι → Polynomial ℂ) * Fn (n + 1) -
          Fn (n + 1) * Matrix.diagonal (0 : ι → Polynomial ℂ)) +
        (((n : Polynomial ℂ) * Polynomial.X) • Fn n +
          (Nn 0 * Fn n - Fn n * Nn 0)) +
        ∑ k ∈ Finset.Icc 1 n,
          (Nn k * Fn (n - k) - Fn (n - k) * Nn k) = 0 := by
    intro n
    have hdiag : Matrix.diagonal (0 : ι → Polynomial ℂ) * Fn (n + 1) -
        Fn (n + 1) * Matrix.diagonal (0 : ι → Polynomial ℂ) = 0 := by
      funext p q
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h0 := hrecN n
    rw [Finset.sum_range_succ'] at h0
    rw [hIcc n, hdiag, zero_add]
    simpa only [Nat.sub_zero, add_assoc, add_comm, add_left_comm] using h0
  have hDN : Matrix.diagonal (0 : ι → Polynomial ℂ) * Nn 0 =
      Nn 0 * Matrix.diagonal (0 : ι → Polynomial ℂ) := by
    funext p q
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hFnzero : ∀ n : ℕ, 1 ≤ n → Fn n = 0 :=
    identityLimitRecursion (fun _ : ι => (0 : Polynomial ℂ)) Polynomial.X
      Polynomial.X_ne_zero Nn hN0nil hDN Fn hFn0 hrec
  funext p q
  rw [Matrix.one_apply]
  let Y : laur.1 := E p q - if p = q then (1 : laur.1) else 0
  have hY : Y = 0 := by
    apply LaurentCompletionPresentation.eq_zero_of_coefficient laur.presentation Y
    intro j k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Y, map_sub, hE_zero p q j]
      by_cases hpq : p = q <;>
        simp [hpq, LaurentCompletionPresentation.coefficient, laurentCoefficient_one]
    · by_cases hkneg : k < 0
      · simp only [Y, map_sub, hE_nonneg p q j k hkneg]
        have hone : LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
            (if p = q then (1 : laur.1) else 0) = 0 := by
          by_cases hpq : p = q
          · subst hpq
            simp [laurentCoefficient_one, hk0]
          · simp [hpq]
        simp [hone]
      · have hkpos : 0 < k := lt_of_le_of_ne (le_of_not_gt hkneg) (Ne.symm hk0)
        have hF := hFnzero k.toNat (by omega)
        have hz := laurentZPoly_eq_zero_iff hdegA laur (k.toNat : ℤ) (E p q)
        have hcoeff : LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (E p q) = 0 := by
          have hz' := hz.mp (by
            have h := congrArg (fun M : Matrix ι ι (Polynomial ℂ) => M p q) hF
            simpa [Fn, Matrix.of_apply] using h)
          have hkcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hkpos.le
          rw [hkcast] at hz'
          exact hz' j
        have hone : LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
            (if p = q then (1 : laur.1) else 0) = 0 := by
          by_cases hpq : p = q
          · subst hpq
            simp [laurentCoefficient_one, hk0]
          · simp [hpq]
        simp [Y, hcoeff, hone]
  have : E p q - (if p = q then (1 : laur.1) else 0) = 0 := hY
  rwa [sub_eq_zero] at this

end HodgeAtoms
