module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient.linear
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_bulk_step

public noncomputable section

namespace HodgeAtoms

open scoped Classical

/-- The polynomial coefficient of the fundamental solution is additive over finite sums of
input polynomials. -/
theorem fundamentalSolutionPolynomialCoefficient_finset_sum
    {R₀ H D J I α : Type*} [CommRing R₀] [Algebra ℚ (Polynomial R₀)]
    [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H)
    (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (s : Finset α) (f : α → ((I × ℕ) →₀ Polynomial R₀))
    (d2 : D) (m2 : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (∑ x ∈ s, f x) d2 m2 i =
      ∑ x ∈ s, fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator
        basis basisOdd (f x) d2 m2 i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold fundamentalSolutionPolynomialCoefficient
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      fundamentalSolutionPolynomialCoefficient_add, ih]

/-- The new positive input of the left bulk derivative: the loop-shifted derivative of the
coefficient input plus the signed convolution with the constant-section product inputs. -/
def bulkDerivativeInput {R₀ D J I : Type*} [CommRing R₀] [Algebra ℚ (Polynomial R₀)]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (theta : J → ℤ) (a : J)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀)) :
    D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀) := by
  classical
  let shiftOne (v : (I × ℕ) →₀ Polynomial R₀) : (I × ℕ) →₀ Polynomial R₀ :=
    v.mapDomain (fun u : I × ℕ => (u.1, u.2 + 1))
  let scale (c : Polynomial R₀) (v : (I × ℕ) →₀ Polynomial R₀) :
      (I × ℕ) →₀ Polynomial R₀ :=
    v.mapRange (fun c' => c * c') (mul_zero c)
  let conv (d₁ : D) (m₁ : J →₀ ℕ) (d₂ : D) (m₂ : J →₀ ℕ) :
      (I × ℕ) →₀ Polynomial R₀ :=
    (p d₁ m₁).sum fun term c =>
      ((q term.1 d₂ m₂).mapRange (fun c' => c * c') (mul_zero c)).mapDomain
        (fun u : I × ℕ => (u.1, u.2 + term.2))
  exact fun d m =>
    if ∃ j, Odd (theta j) ∧ 1 < m j then 0 else
    scale (((fourierLeftBulkCoefficient
        (fun j => if Odd (theta j) then (1 : ℤ) else 0) a m : ℤ) : Polynomial R₀))
      (shiftOne (p d (m + Finsupp.single a 1))) +
    ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
      (((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
        ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
        conv ds.1 ns.1 ds.2 ns.2)

/-- If the bulk quantum differential equation holds for every constant basis section, then
the left bulk derivative of the fundamental-solution tangent coefficient of any positive
input is again a tangent coefficient, of the input `bulkDerivativeInput`. -/
theorem fundamentalSolutionTangentCoefficient_bulk_derivative_of_qde
    {R₀ H D J I : Type*} [CommRing R₀] [Algebra ℚ (Polynomial R₀)]
    [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddCommMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H)
    (bulk : J → H) (odd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool)
    (theta : J → ℤ) (hoddθ : ∀ j, odd j = decide (Odd (theta j)))
    (a : J)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀))
    (hq_loop : ∀ (i : I) (d : D) (m : J →₀ ℕ) (term : I × ℕ),
      (q i d m) term ≠ 0 → term.2 = 0)
    (hQDE : ∀ (i : I) (d : D) (m : J →₀ ℕ) (j : ℕ),
      (((fourierLeftBulkCoefficient
          (fun c => if Odd (theta c) then (1 : ℤ) else 0) a m : ℤ) : Polynomial R₀) •
        genusZeroFundamentalSolution pairing bulk odd correlator (basis i) (basisOdd i)
          d (m + Finsupp.single a 1) (j + 1)) =
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        (q i) d m (-(j : ℤ)))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀))
    (d : D) (m : J →₀ ℕ) (t : ℤ) :
    (((fourierLeftBulkCoefficient
        (fun c => if Odd (theta c) then (1 : ℤ) else 0) a m : ℤ) : Polynomial R₀) •
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        p d (m + Finsupp.single a 1) (t - 1)) =
    fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
      (bulkDerivativeInput theta a q p) d m t := by
  classical
  -- The coefficient function used in the fundamental solution expansion and its parity.
  let w0 : J → ℤ := fun j => if odd j then (1 : ℤ) else 0
  have hOdd0 : ∀ j, Odd (w0 j) ↔ Odd (theta j) := by
    intro j
    have hj := hoddθ j
    by_cases h : odd j = true
    · have ho : Odd (theta j) := by
        rw [hj] at h
        simpa using h
      simp [w0, h, ho]
    · have hno : ¬ Odd (theta j) := by
        rw [hj] at h
        simpa using h
      simp [w0, h, hno]
  have hKsign : ∀ l : List J,
      bulkKoszulSign (fun j => if odd j then (1 : ℤ) else 0) l.get =
        bulkKoszulSign theta l.get := by
    intro l
    unfold bulkKoszulSign
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : a < b ∧ Odd (w0 (l.get a)) ∧ Odd (w0 (l.get b)) ∧ l.get b < l.get a
    · rw [if_pos hb, if_pos ⟨hb.1, (hOdd0 _).mp hb.2.1, (hOdd0 _).mp hb.2.2.1, hb.2.2.2⟩]
    · rw [if_neg hb, if_neg]
      intro hb2
      exact hb ⟨hb2.1, (hOdd0 _).mpr hb2.2.1, (hOdd0 _).mpr hb2.2.2.1, hb2.2.2.2⟩
  have hcoeff_eq : ∀ (n : J →₀ ℕ),
      fourierLeftBulkCoefficient w0 a n = fourierLeftBulkCoefficient theta a n := by
    intro n
    rw [fourierLeftBulkCoefficient_def, fourierLeftBulkCoefficient_def]
    have hex : (∃ i, Odd (w0 i) ∧ 1 < n i + Finsupp.single a 1 i) ↔
        (∃ i, Odd (theta i) ∧ 1 < n i + Finsupp.single a 1 i) := by
      apply exists_congr; intro i; exact and_congr_left' (hOdd0 i)
    by_cases h : ∃ i, Odd (w0 i) ∧ 1 < n i + Finsupp.single a 1 i
    · rw [if_pos h, if_pos (hex.mp h)]
    · rw [if_neg h, if_neg (fun hh => h (hex.mpr hh))]
      have hsum : (if Odd (w0 a) then n.sum (fun i n => if i < a ∧ Odd (w0 i) then n else 0) else 0)
          = (if Odd (theta a) then n.sum (fun i n => if i < a ∧ Odd (theta i) then n else 0) else 0) := by
        by_cases ha : Odd (theta a)
        · have ha0 : Odd (w0 a) := (hOdd0 a).mpr ha
          rw [if_pos ha0, if_pos ha]
          apply Finsupp.sum_congr; intro i _
          by_cases hi : Odd (theta i)
          · have hi0 : Odd (w0 i) := (hOdd0 i).mpr hi
            simp [hi, hi0]
          · have hi0 : ¬ Odd (w0 i) := fun hh => hi ((hOdd0 i).mp hh)
            simp [hi, hi0]
        · have ha0 : ¬ Odd (w0 a) := fun hh => ha ((hOdd0 a).mp hh)
          rw [if_neg ha0, if_neg ha]
      rw [hsum]
  -- Local shift and scalar helpers on input polynomials.
  let shiftBy : ℕ → ((I × ℕ) →₀ Polynomial R₀) → ((I × ℕ) →₀ Polynomial R₀) :=
    fun z v => v.mapDomain (fun u : I × ℕ => (u.1, u.2 + z))
  let scale : Polynomial R₀ → ((I × ℕ) →₀ Polynomial R₀) → ((I × ℕ) →₀ Polynomial R₀) :=
    fun c v => v.mapRange (fun c' => c * c') (mul_zero c)
  have hFP_shift : ∀ (z : ℕ) (v : (I × ℕ) →₀ Polynomial R₀) (d2 : D) (m2 : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (shiftBy z v) d2 m2 i =
        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          v d2 m2 (i - z) := by
    intro z v d2 m2 i
    unfold shiftBy fundamentalSolutionPolynomialCoefficient
    rw [Finsupp.sum_mapDomain_index]
    · apply Finsupp.sum_congr
      intro term c
      dsimp only
      have hcond : (i ≤ (((term.2 + z : ℕ) : ℤ))) ↔ (i - z ≤ (term.2 : ℤ)) := by
        push_cast; omega
      have hnat : ((((term.2 + z : ℕ) : ℤ) - i).toNat) =
          (((term.2 : ℤ) - (i - z)).toNat) := by
        congr 1; push_cast; ring
      by_cases h : i - z ≤ (term.2 : ℤ)
      · rw [if_pos (hcond.mpr h), if_pos h, hnat]
      · rw [if_neg (fun hh => h (hcond.mp hh)), if_neg h]
    · intro b
      split_ifs <;> simp
    · intro b c1 c2
      split_ifs <;> simp [add_smul]
  have hFP_scale : ∀ (c : Polynomial R₀) (v : (I × ℕ) →₀ Polynomial R₀)
      (d2 : D) (m2 : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (scale c v) d2 m2 i =
        c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          v d2 m2 i := by
    intro c v d2 m2 i
    exact fundamentalSolutionPolynomialCoefficient_smul pairing bulk odd correlator basis basisOdd
      c v d2 m2 i
  have hFP_add : ∀ (v w : (I × ℕ) →₀ Polynomial R₀) (d2 : D) (m2 : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (v + w) d2 m2 i =
        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            v d2 m2 i +
          fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            w d2 m2 i := by
    intro v w d2 m2 i
    exact fundamentalSolutionPolynomialCoefficient_add pairing bulk odd correlator basis basisOdd
      v w d2 m2 i
  let conv (d1 : D) (m1 : J →₀ ℕ) (d2 : D) (m2 : J →₀ ℕ) : (I × ℕ) →₀ Polynomial R₀ :=
    (p d1 m1).sum fun term c => shiftBy term.2 (scale c (q term.1 d2 m2))
  have hFP_conv : ∀ (d1 : D) (m1 : J →₀ ℕ) (dq : D) (mq : J →₀ ℕ)
      (dT : D) (mT : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (conv d1 m1 dq mq) dT mT i =
        (p d1 m1).sum fun term c =>
          c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (q term.1 dq mq) dT mT (i - (term.2 : ℤ)) := by
    intro d1 m1 dq mq dT mT i
    rw [show conv d1 m1 dq mq =
      ∑ term ∈ (p d1 m1).support, shiftBy term.2 (scale (p d1 m1 term) (q term.1 dq mq)) by
        simp [conv, Finsupp.sum]]
    refine (fundamentalSolutionPolynomialCoefficient_finset_sum pairing bulk odd correlator
      basis basisOdd (p d1 m1).support
      (fun (term : I × ℕ) => shiftBy term.2 (scale (p d1 m1 term) (q term.1 dq mq)))
      dT mT i).trans ?_
    rw [show (p d1 m1).sum (fun term c =>
        c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (q term.1 dq mq) dT mT (i - (term.2 : ℤ))) =
      ∑ term ∈ (p d1 m1).support, (p d1 m1 term) •
        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (q term.1 dq mq) dT mT (i - (term.2 : ℤ)) by
        simp [Finsupp.sum]]
    apply Finset.sum_congr rfl
    intro term _
    rw [hFP_shift, hFP_scale]
  let coeffJ : (J →₀ ℕ) → Polynomial R₀ :=
    fun n => ((fourierLeftBulkCoefficient
      (fun j => if Odd (theta j) then (1 : ℤ) else 0) a n : ℤ) : Polynomial R₀)
  let Dpart : D → (J →₀ ℕ) → (I × ℕ) →₀ Polynomial R₀ :=
    fun dd nn => scale (coeffJ nn) (shiftBy 1 (p dd (nn + Finsupp.single a 1)))
  let Cpart : D → (J →₀ ℕ) → (I × ℕ) →₀ Polynomial R₀ :=
    fun dd nn =>
      ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal nn,
        (((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
          ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
          conv ds.1 ns.1 ds.2 ns.2)
  have hP'_eq : ∀ (dd : D) (nn : J →₀ ℕ),
      (∀ j, odd j = true → nn j ≤ 1) →
      bulkDerivativeInput theta a q p dd nn = Dpart dd nn + Cpart dd nn := by
    intro dd nn hsq
    unfold bulkDerivativeInput
    dsimp only
    have hcond : ¬ ∃ j, Odd (theta j) ∧ 1 < nn j := by
      rintro ⟨j, hj, hlt⟩
      have hjt : odd j = true := by
        rw [hoddθ j]; exact decide_eq_true hj
      exact (Nat.not_lt.mpr (hsq j hjt)) hlt
    rw [if_neg hcond]
  have hScale_smul : ∀ (c : Polynomial R₀) (v : (I × ℕ) →₀ Polynomial R₀),
      scale c v = c • v := by
    intro c v
    ext u
    simp [scale, Finsupp.mapRange_apply, smul_eq_mul]
  -- A basis input supported at the origin.
  let originInput : I → D → (J →₀ ℕ) → (I × ℕ) →₀ Polynomial R₀ :=
    fun i dd nn => if dd = 0 ∧ nn = 0 then Finsupp.single (i, 0) (1 : Polynomial R₀) else 0
  have hQDE_FP : ∀ (i : I) (dd : D) (nn : J →₀ ℕ) (tt : ℤ),
      (∀ j, odd j = true → nn j ≤ 1) →
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (q i) dd nn tt =
        coeffJ nn • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
          basis basisOdd (Finsupp.single (i, 0) (1 : Polynomial R₀)) dd
          (nn + Finsupp.single a 1) (tt - 1) := by
    intro i dd nn tt hnn
    have hmsne : nn + Finsupp.single a (1 : ℕ) ≠ 0 := by
      intro h0
      have h2 : (nn + Finsupp.single a (1 : ℕ)) a = 0 := by rw [h0]; simp
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h2
      omega
    have hFP_zero : ∀ (ii : I) (ss : ℤ), 0 < ss →
        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (Finsupp.single (ii, (0 : ℕ)) (1 : Polynomial R₀)) dd
          (nn + Finsupp.single a 1) ss = 0 := by
      intro ii ss hss
      apply fundamentalSolutionPolynomialCoefficient_above
      intro term hterm
      rw [Finsupp.mem_support_iff] at hterm
      have hterm_eq : term = (ii, 0) := by
        by_contra hne
        rw [Finsupp.single_eq_of_ne hne] at hterm
        exact hterm rfl
      rw [hterm_eq]
      simp at hss ⊢
      exact hss
    by_cases htt : tt ≤ 0
    · let j : ℕ := (-tt).toNat
      have hj : -(j : ℤ) = tt := by
        dsimp [j]
        have h1 : 0 ≤ -tt := by omega
        rw [Int.toNat_of_nonneg h1]
        ring
      have hz : tt - 1 ≤ 0 := by omega
      have hzpow : (1 - tt).toNat = j + 1 := by
        dsimp [j]
        have h1 : (1 - tt : ℤ) = (1 : ℤ) + (-tt) := by ring
        rw [h1, Int.toNat_add (by norm_num) (by omega)]
        omega
      have hq := hQDE i dd nn j
      rw [hj] at hq
      have hFPdef : fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
          basis basisOdd (Finsupp.single (i, (0 : ℕ)) (1 : Polynomial R₀)) dd
          (nn + Finsupp.single a 1) (tt - 1) =
          genusZeroFundamentalSolution pairing bulk odd correlator (basis i) (basisOdd i)
            dd (nn + Finsupp.single a 1) (1 - tt).toNat := by
        unfold fundamentalSolutionPolynomialCoefficient
        rw [Finsupp.sum_single_index]
        · have hz : tt - 1 ≤ (0 : ℤ) := by omega
          simp only [Nat.cast_zero, hz, if_true, one_smul]
          congr 1
          congr 1
          rw [show (0 : ℤ) - (tt - 1) = 1 - tt by ring]
        · simp [hz]
      rw [hFPdef, hzpow, ← hq]
    · have hpos : 0 < tt := by omega
      have hq_zero : fundamentalSolutionTangentCoefficient pairing bulk odd correlator
          basis basisOdd (q i) dd nn tt = 0 := by
        rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis
          basisOdd (q i) dd nn tt hnn]
        refine Finset.sum_eq_zero fun ds _ => Finset.sum_eq_zero fun ns _ => ?_
        have hFPq0 : fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
            basis basisOdd (q i ds.1 ns.1) ds.2 ns.2 tt = 0 := by
          apply fundamentalSolutionPolynomialCoefficient_above
          intro term hterm
          have hzero := hq_loop i ds.1 ns.1 term
          have hne : (q i ds.1 ns.1) term ≠ 0 := Finsupp.mem_support_iff.mp hterm
          have htz : term.2 = 0 := hzero hne
          rw [htz]
          exact_mod_cast hpos
        rw [hFPq0, smul_zero]
      rw [hq_zero]
      by_cases htt1 : tt = 1
      · rw [htt1]
        have hFP0 : fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
            basis basisOdd (Finsupp.single (i, (0 : ℕ)) (1 : Polynomial R₀)) dd
            (nn + Finsupp.single a 1) (1 - 1) = 0 := by
          unfold fundamentalSolutionPolynomialCoefficient
          rw [Finsupp.sum_single_index]
          · have h10 : (1 : ℤ) - 1 = 0 := by ring
            rw [h10]
            have hne : ¬ (dd = 0 ∧ nn + Finsupp.single a 1 = 0) := by
              intro h; exact hmsne h.2
            simp only [Int.cast_zero, le_refl, ite_true, one_smul, zero_sub,
              Int.toNat_zero]
            simp [genusZeroFundamentalSolution, hne]
          · simp only [le_refl, ite_true, one_smul, zero_sub, Int.toNat_zero]
            simp
        rw [hFP0, smul_zero]
      · have hgt1 : 1 < tt := by omega
        rw [hFP_zero i (tt - 1) (by omega), smul_zero]
  have hCpart_expand : ∀ (dd : D) (nn : J →₀ ℕ) (dT : D) (mT : J →₀ ℕ) (ii : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (Cpart dd nn) dT mT ii =
        ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal nn,
          ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
            ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
          ((p ds.1 ns.1).sum fun term c =>
            c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1 ds.2 ns.2) dT mT (ii - (term.2 : ℤ))) := by
    intro dd nn dT mT ii
    rw [show Cpart dd nn = ∑ ds ∈ Finset.antidiagonal dd,
        ∑ ns ∈ Finset.antidiagonal nn,
          ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
            ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
          conv ds.1 ns.1 ds.2 ns.2 by rfl]
    refine (fundamentalSolutionPolynomialCoefficient_finset_sum pairing bulk odd correlator
      basis basisOdd (Finset.antidiagonal dd)
      (fun (ds : D × D) => ∑ ns ∈ Finset.antidiagonal nn,
        ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
          ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
        conv ds.1 ns.1 ds.2 ns.2) dT mT ii).trans ?_
    apply Finset.sum_congr rfl
    intro ds _
    refine (fundamentalSolutionPolynomialCoefficient_finset_sum pairing bulk odd correlator
      basis basisOdd (Finset.antidiagonal nn)
      (fun (ns : (J →₀ ℕ) × (J →₀ ℕ)) =>
        ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
          ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
        conv ds.1 ns.1 ds.2 ns.2) dT mT ii).trans ?_
    apply Finset.sum_congr rfl
    intro ns _
    rw [show (((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
        ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
        conv ds.1 ns.1 ds.2 ns.2) =
        scale (((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
        ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀))) (conv ds.1 ns.1 ds.2 ns.2) by
      rw [hScale_smul]]
    rw [hFP_scale, hFP_conv]
  have hCp : ∀ (dd : D) (mm : J →₀ ℕ) (tt : ℤ),
      (∀ j, odd j = true → mm j ≤ 1) →
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (Cpart) dd mm tt =
        ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
            ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
          ((p ds.1 ns.1).sum fun term c =>
            c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ))) := by
    intro dd mm tt hmm
    let signA : (J →₀ ℕ) → (J →₀ ℕ) → Polynomial R₀ := fun m1 m2 =>
      (((-1 : ℤ) ^ bulkCrossExp theta m1 m2 : ℤ) : Polynomial R₀)
    let derivA : (J →₀ ℕ) → Polynomial R₀ := fun m1 =>
      ((bulkDerivSign theta a m1 : ℤ) : Polynomial R₀)
    rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
      (Cpart) dd mm tt hmm]
    simp_rw [hKsign, bulkKoszulSign_sort_append]
    simp_rw [← Int.cast_smul_eq_zsmul (Polynomial R₀)]
    -- Canonical triple sum obtained after expanding the convolution input.
    let G : D → D → D → (J →₀ ℕ) → (J →₀ ℕ) → (J →₀ ℕ) → H :=
      fun dp dq dM mp mq mM =>
        (signA (mp + mq) mM * (signA mp mq * derivA mp)) •
          ((p dp mp).sum fun term c =>
            c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1 dq mq) dM mM (tt - (term.2 : ℤ)))
    have hLcanon :
        (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (Cpart ds.1 ns.1) ds.2 ns.2 tt) =
          ∑ uD ∈ Finset.antidiagonal dd, ∑ eD ∈ Finset.antidiagonal uD.2,
            ∑ uM ∈ Finset.antidiagonal mm, ∑ eM ∈ Finset.antidiagonal uM.2,
              G uD.1 eD.1 eD.2 uM.1 eM.1 eM.2 := by
      -- Distribute the outer sign into the inner sums and combine scalars.
      have hstep1 : ∀ (ds : D × D) (ns : (J →₀ ℕ) × (J →₀ ℕ)),
          (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) •
            (∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns'.1 ns'.2 * derivA ns'.1) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ)))) =
            ∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ))) := by
        intro ds ns
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro ds' _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro ns' _
        rw [smul_smul]
      have hLexpand :
          (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
            (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) •
              fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (Cpart ds.1 ns.1) ds.2 ns.2 tt) =
          ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
            ∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ))) := by
        apply Finset.sum_congr rfl
        intro ds _
        apply Finset.sum_congr rfl
        intro ns _
        rw [hCpart_expand]
        rw [hstep1 ds ns]
      rw [hLexpand]
      -- Reorder the sums to expose the curve triple antidiagonal sum.
      have hcurve_outer :
          (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
            ∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ)))) =
          ∑ ds ∈ Finset.antidiagonal dd, ∑ ds' ∈ Finset.antidiagonal ds.1,
            ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ))) := by
        apply Finset.sum_congr rfl
        intro ds _
        rw [Finset.sum_comm]
      rw [hcurve_outer]
      -- Apply the curve triple antidiagonal reindexing.
      have hcurve_reindex :
          (∑ ds ∈ Finset.antidiagonal dd, ∑ ds' ∈ Finset.antidiagonal ds.1,
            ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ)))) =
          ∑ uD ∈ Finset.antidiagonal dd, ∑ eD ∈ Finset.antidiagonal uD.2,
            ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
                ((p uD.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 eD.1 ns'.2) eD.2 ns.2
                    (tt - (term.2 : ℤ))) := by
        refine Eq.trans ?_ (Finset.sum_congr rfl fun uD _ =>
          Finset.sum_congr rfl fun eD _ => rfl)
        exact sum_antidiagonal_triple dd (fun dp dq dM =>
          ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
            (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
              ((p dp ns'.1).sum fun term c =>
                c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                  basis basisOdd (q term.1 dq ns'.2) dM ns.2 (tt - (term.2 : ℤ))))
      rw [hcurve_reindex]
      -- Apply the bulk triple antidiagonal reindexing inside each fixed curve split.
      -- First expose the inner bulk reindexing as a rewrite under the curve sums.
      apply Finset.sum_congr rfl
      intro uD _
      apply Finset.sum_congr rfl
      intro eD _
      have hbulk_outer :
          (∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
            (signA ns.1 ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
              ((p uD.1 ns'.1).sum fun term c =>
                c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                  basis basisOdd (q term.1 eD.1 ns'.2) eD.2 ns.2
                  (tt - (term.2 : ℤ)))) =
          ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
            (signA (ns'.1 + ns'.2) ns.2 * (signA ns'.1 ns'.2 * derivA ns'.1)) •
              ((p uD.1 ns'.1).sum fun term c =>
                c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                  basis basisOdd (q term.1 eD.1 ns'.2) eD.2 ns.2
                  (tt - (term.2 : ℤ))) := by
        apply Finset.sum_congr rfl
        intro ns hns
        apply Finset.sum_congr rfl
        intro ns' hns'
        rw [Finset.mem_antidiagonal.mp hns']
      rw [hbulk_outer]
      refine (sum_antidiagonal_triple mm (fun mp mq mM =>
        (signA (mp + mq) mM * (signA mp mq * derivA mp)) •
          ((p uD.1 mp).sum fun term c =>
            c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1 eD.1 mq) eD.2 mM (tt - (term.2 : ℤ))))).trans ?_
      apply Finset.sum_congr rfl
      intro uM _
      apply Finset.sum_congr rfl
      intro eM _
      rfl
    -- Rewrite the LHS to the canonical triple sum.
    rw [hLcanon]
    -- Expand the right-hand side in the same canonical triple sum.
    have hRcanon :
        (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          (signA ns.1 ns.2 * derivA ns.1) •
            ((p ds.1 ns.1).sum fun term c =>
              c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)))) =
          ∑ uD ∈ Finset.antidiagonal dd, ∑ eD ∈ Finset.antidiagonal uD.2,
            ∑ uM ∈ Finset.antidiagonal mm, ∑ eM ∈ Finset.antidiagonal uM.2,
              (signA uM.1 uM.2 * derivA uM.1) •
                ((p uD.1 uM.1).sum fun term c =>
                  (signA eM.1 eM.2 * c) •
                    fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                      (q term.1 eD.1 eM.1) eD.2 eM.2 (tt - (term.2 : ℤ))) := by
      have hsq_of_mem : ∀ {m1 m2 : J →₀ ℕ}, m1 + m2 = mm →
          ∀ j, odd j = true → m2 j ≤ 1 := by
        intro m1 m2 hm j hj
        have hle : m2 j ≤ mm j := by
          rw [← hm, Finsupp.add_apply]
          exact Nat.le_add_left _ _
        exact le_trans hle (hmm j hj)
      have hleaf : ∀ (ds : D × D) (ns : (J →₀ ℕ) × (J →₀ ℕ))
          (hns : ns ∈ Finset.antidiagonal mm) (term : I × ℕ) (c : Polynomial R₀),
          c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)) =
            ∑ eD ∈ Finset.antidiagonal ds.2, ∑ eM ∈ Finset.antidiagonal ns.2,
              c • (((-1 : ℤ) ^ bulkCrossExp theta eM.1 eM.2 : ℤ) :
                Polynomial R₀) •
                fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                  basis basisOdd (q term.1 eD.1 eM.1) eD.2 eM.2 (tt - (term.2 : ℤ)) := by
        intro ds ns hns term c
        rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ))
          (hsq_of_mem (Finset.mem_antidiagonal.mp hns))]
        dsimp only
        simp_rw [hKsign, bulkKoszulSign_sort_append]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro eD _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro eM _
        rw [Int.cast_smul_eq_zsmul (Polynomial R₀)]
      have hLexpand :
          (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
            (signA ns.1 ns.2 * derivA ns.1) •
              ((p ds.1 ns.1).sum fun term c =>
                c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                  (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)))) =
            ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
              ∑ eD ∈ Finset.antidiagonal ds.2, ∑ eM ∈ Finset.antidiagonal ns.2,
                ∑ term ∈ (p ds.1 ns.1).support,
                  (signA ns.1 ns.2 * derivA ns.1) •
                    ((p ds.1 ns.1 term) •
                      (signA eM.1 eM.2 •
                        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                          basis basisOdd (q term.1 eD.1 eM.1) eD.2 eM.2
                          (tt - (term.2 : ℤ)))) := by
        apply Finset.sum_congr rfl
        intro ds _
        apply Finset.sum_congr rfl
        intro ns hns
        rw [show (p ds.1 ns.1).sum (fun term c =>
              c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ))) =
              ∑ term ∈ (p ds.1 ns.1).support,
                (p ds.1 ns.1 term) •
                  fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                    (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)) by simp [Finsupp.sum]]
        rw [Finset.smul_sum]
        -- Distribute the outer scalar and expand each term.
        have hinner :
            (∑ term ∈ (p ds.1 ns.1).support,
              (signA ns.1 ns.2 * derivA ns.1) •
                ((p ds.1 ns.1 term) •
                  fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                    (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)))) =
            ∑ term ∈ (p ds.1 ns.1).support,
              ∑ eD ∈ Finset.antidiagonal ds.2, ∑ eM ∈ Finset.antidiagonal ns.2,
                (signA ns.1 ns.2 * derivA ns.1) •
                  ((p ds.1 ns.1 term) •
                    (signA eM.1 eM.2 •
                      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                        basis basisOdd (q term.1 eD.1 eM.1) eD.2 eM.2
                        (tt - (term.2 : ℤ)))) := by
          apply Finset.sum_congr rfl
          intro term _
          rw [hleaf ds ns hns term (p ds.1 ns.1 term)]
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro eD _
          rw [Finset.smul_sum]
        rw [hinner]
        -- Swap the term sum to the inside of the two expansion sums.
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro eD _
        rw [Finset.sum_comm]
      rw [hLexpand]
      -- Swap the outer bulk sum and the inner curve split sum.
      apply Finset.sum_congr rfl
      intro uD _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro eD _
      apply Finset.sum_congr rfl
      intro uM _
      apply Finset.sum_congr rfl
      intro eM _
      rw [show (p uD.1 uM.1).sum (fun term c =>
          (signA eM.1 eM.2 * c) •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1 eD.1 eM.1) eD.2 eM.2 (tt - (term.2 : ℤ))) =
          ∑ term ∈ (p uD.1 uM.1).support,
            (signA eM.1 eM.2 * (p uD.1 uM.1 term)) •
              fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (q term.1 eD.1 eM.1) eD.2 eM.2 (tt - (term.2 : ℤ)) by
        simp [Finsupp.sum]]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro term _
      simp only [smul_smul]
      congr 1
      ring
    rw [hRcanon]
    -- Compare the two canonical triple sums using the associativity of the Koszul sign.
    apply Finset.sum_congr rfl
    intro uD _
    apply Finset.sum_congr rfl
    intro eD _
    apply Finset.sum_congr rfl
    intro uM huM
    apply Finset.sum_congr rfl
    intro eM heM
    have hsum : eM.1 + eM.2 = uM.2 := Finset.mem_antidiagonal.mp heM
    have hodd_total : ∀ j, Odd (theta j) → (uM.1 + eM.1 + eM.2) j ≤ 1 := by
      intro j hj
      have htot : uM.1 + eM.1 + eM.2 = mm := by
        rw [add_assoc, hsum, Finset.mem_antidiagonal.mp huM]
      rw [htot]
      exact hmm j (by rw [hoddθ j]; exact decide_eq_true hj)
    have hspin : signA (uM.1 + eM.1) eM.2 * signA uM.1 eM.1 =
        signA uM.1 (eM.1 + eM.2) * signA eM.1 eM.2 := by
      have hKs := bulkKoszulSign_sort_sort_mul_assoc theta uM.1 eM.1 eM.2 hodd_total
      simp only [bulkKoszulSign_sort_append] at hKs
      have hZ : ((-1 : ℤ) ^ bulkCrossExp theta (uM.1 + eM.1) eM.2) *
          ((-1 : ℤ) ^ bulkCrossExp theta uM.1 eM.1) =
          ((-1 : ℤ) ^ bulkCrossExp theta uM.1 (eM.1 + eM.2)) *
            ((-1 : ℤ) ^ bulkCrossExp theta eM.1 eM.2) := by
        rw [mul_comm ((-1 : ℤ) ^ bulkCrossExp theta (uM.1 + eM.1) eM.2)]
        exact hKs
      dsimp [signA]
      have hcast := congrArg (fun n : ℤ => (n : Polynomial R₀)) hZ
      simpa [Int.cast_mul] using hcast
    have hscalar : (signA (uM.1 + eM.1) eM.2 * signA uM.1 eM.1) * derivA uM.1 =
        (signA uM.1 uM.2 * derivA uM.1) * signA eM.1 eM.2 := by
      rw [hspin, ← hsum]
      ring
    dsimp only [G]
    simp_rw [Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro term _
    have hLfac : signA (uM.1 + eM.1) eM.2 * (signA uM.1 eM.1 * derivA uM.1) =
        (signA (uM.1 + eM.1) eM.2 * signA uM.1 eM.1) * derivA uM.1 := by ring
    have hsc : (signA (uM.1 + eM.1) eM.2 * (signA uM.1 eM.1 * derivA uM.1)) *
          (p uD.1 uM.1 term) =
        (signA uM.1 uM.2 * derivA uM.1) * (signA eM.1 eM.2 * (p uD.1 uM.1 term)) := by
      rw [hLfac, hscalar]
      ring
    simp only [smul_smul]
    rw [hsc]
  -- Local algebra for polynomials supported on a single loop level.
  have hFP_single : ∀ (ii : I) (dT : D) (mT : J →₀ ℕ) (ss : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (Finsupp.single (ii, (0 : ℕ)) (1 : Polynomial R₀)) dT mT ss =
        if ss ≤ 0 then
          (1 : Polynomial R₀) • genusZeroFundamentalSolution pairing bulk odd correlator
            (basis ii) (basisOdd ii) dT mT (-ss).toNat
        else 0 := by
    intro ii dT mT ss
    unfold fundamentalSolutionPolynomialCoefficient
    rw [Finsupp.sum_single_index]
    · simp only [Prod.snd, Nat.cast_zero]
      by_cases hs : ss ≤ 0
      · rw [if_pos hs, if_pos hs]
        simp only [one_smul]
        congr 1
        rw [zero_sub]
      · rw [if_neg hs, if_neg hs]
    · simp
  have hFP_expand_single : ∀ (v : (I × ℕ) →₀ Polynomial R₀) (dT : D)
      (mT : J →₀ ℕ) (ss : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          v dT mT ss =
        v.sum fun term c =>
          c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (Finsupp.single (term.1, (0 : ℕ)) (1 : Polynomial R₀)) dT mT
            (ss - (term.2 : ℤ)) := by
    intro v dT mT ss
    conv_lhs => unfold fundamentalSolutionPolynomialCoefficient
    apply Finsupp.sum_congr
    intro term hterm
    rw [hFP_single term.1 dT mT (ss - (term.2 : ℤ))]
    by_cases h : ss ≤ (term.2 : ℤ)
    · have h' : ss - (term.2 : ℤ) ≤ 0 := by omega
      rw [if_pos h, if_pos h']
      simp only [one_smul]
      congr 1
      congr 1
      rw [show (term.2 : ℤ) - ss = -(ss - (term.2 : ℤ)) by ring]
    · have h' : ¬ ss - (term.2 : ℤ) ≤ 0 := by omega
      rw [if_neg h, if_neg h', smul_zero]
  have hDpart_FSC : ∀ (dd : D) (mm : J →₀ ℕ) (tt : ℤ),
      (∀ j, odd j = true → mm j ≤ 1) →
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (Dpart) dd mm tt =
        ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) •
            (coeffJ ns.1 •
              fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (p ds.1 (ns.1 + Finsupp.single a 1)) ds.2 ns.2 (tt - 1))) := by
    intro dd mm tt hsq
    rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
      (Dpart) dd mm tt hsq]
    simp_rw [hKsign, bulkKoszulSign_sort_append]
    simp_rw [← Int.cast_smul_eq_zsmul (Polynomial R₀)]
    apply Finset.sum_congr rfl
    intro ds _
    apply Finset.sum_congr rfl
    intro ns _
    have hD : Dpart ds.1 ns.1 = scale (coeffJ ns.1) (shiftBy 1 (p ds.1 (ns.1 + Finsupp.single a 1))) := by
      rfl
    rw [hD, hFP_scale, hFP_shift]
    simp
  have hCpart_FSC : ∀ (dd : D) (mm : J →₀ ℕ) (tt : ℤ),
      (∀ j, odd j = true → mm j ≤ 1) →
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (Cpart) dd mm tt =
        ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
            ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀) *
            coeffJ ns.2) •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (p ds.1 ns.1) ds.2 (ns.2 + Finsupp.single a 1) (tt - 1) := by
    intro dd mm tt hsq
    rw [hCp dd mm tt hsq]
    have hsq_ns2 : ∀ (ns : (J →₀ ℕ) × (J →₀ ℕ)), ns ∈ Finset.antidiagonal mm →
        ∀ j, odd j = true → ns.2 j ≤ 1 := by
      intro ns hns j hj
      have hle : ns.2 j ≤ mm j := by
        have hsum := Finset.mem_antidiagonal.mp hns
        rw [← hsum, Finsupp.add_apply]
        exact Nat.le_add_left _ _
      exact le_trans hle (hsq j hj)
    apply Finset.sum_congr rfl
    intro ds _
    apply Finset.sum_congr rfl
    intro ns hns
    let scalarOut : Polynomial R₀ :=
      (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
        ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)
    change scalarOut •
        ((p ds.1 ns.1).sum fun term c =>
          c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
            (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ))) =
      (scalarOut * coeffJ ns.2) •
        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (p ds.1 ns.1) ds.2 (ns.2 + Finsupp.single a 1) (tt - 1)
    have hqleaf : ∀ (term : I × ℕ) (c : Polynomial R₀),
        c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
            (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)) =
          c • (coeffJ ns.2 •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (Finsupp.single (term.1, (0 : ℕ)) (1 : Polynomial R₀)) ds.2
              (ns.2 + Finsupp.single a 1) ((tt - 1) - (term.2 : ℤ))) := by
      intro term c
      rw [hQDE_FP term.1 ds.2 ns.2 (tt - (term.2 : ℤ)) (hsq_ns2 ns hns)]
      congr 2
      ring
    have hp_congr :
        (p ds.1 ns.1).sum (fun term c =>
          c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
            (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ))) =
        (p ds.1 ns.1).sum (fun term c =>
          c • (coeffJ ns.2 •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (Finsupp.single (term.1, (0 : ℕ)) (1 : Polynomial R₀)) ds.2
              (ns.2 + Finsupp.single a 1) ((tt - 1) - (term.2 : ℤ)))) := by
      apply Finsupp.sum_congr
      intro term hterm
      exact hqleaf term (p ds.1 ns.1 term)
    rw [hp_congr]
    rw [hFP_expand_single (p ds.1 ns.1) ds.2 (ns.2 + Finsupp.single a 1) (tt - 1)]
    rw [Finsupp.sum, Finsupp.sum]
    rw [Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro term hterm
    simp only [smul_smul]
    congr 1
    ring
  -- Reindex sums over the antidiagonal of `m` by adding the coordinate `a` to one part.
  have hD_bij : ∀ (F : (J →₀ ℕ) → (J →₀ ℕ) → H),
      (∑ ns ∈ Finset.antidiagonal m, F ns.1 ns.2) =
        ∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
          if Finsupp.single a 1 ≤ ms.1 then
            F (ms.1 - Finsupp.single a 1) ms.2 else 0 := by
    intro F
    classical
    let P : (J →₀ ℕ) × (J →₀ ℕ) → Prop := fun ms => Finsupp.single a 1 ≤ ms.1
    let S := (Finset.antidiagonal (m + Finsupp.single a 1)).filter P
    have hfilter : (∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
          if Finsupp.single a 1 ≤ ms.1 then
            F (ms.1 - Finsupp.single a 1) ms.2 else 0) =
        ∑ ms ∈ S, F (ms.1 - Finsupp.single a 1) ms.2 := by
      rw [Finset.sum_filter]
    rw [hfilter]
    have hsub_add : ∀ (x : J →₀ ℕ),
        (x + Finsupp.single a 1) - Finsupp.single a 1 = x := by
      intro x
      ext j
      simp [Finsupp.tsub_apply]
    have hadd_sub : ∀ (x : J →₀ ℕ), Finsupp.single a 1 ≤ x →
        (x - Finsupp.single a 1) + Finsupp.single a 1 = x :=
      fun x hx => tsub_add_cancel_of_le hx
    refine Finset.sum_bij'
      (fun ns (_ : ns ∈ Finset.antidiagonal m) =>
        (ns.1 + Finsupp.single a 1, ns.2))
      (fun ms (_ : ms ∈ S) => (ms.1 - Finsupp.single a 1, ms.2)) ?_ ?_ ?_ ?_ ?_
    · intro ns hns
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      constructor
      · have hns' := Finset.mem_antidiagonal.mp hns
        rw [add_assoc, add_comm (Finsupp.single a 1) ns.2, ← add_assoc, hns']
      · simp [P, Finsupp.single_le_iff]
    · intro ms hms
      rw [Finset.mem_filter] at hms
      obtain ⟨hms_mem, hms_le⟩ := hms
      have hms_le' : Finsupp.single a (1 : ℕ) ≤ ms.1 := by simpa [P] using hms_le
      rw [Finset.mem_antidiagonal]
      ext j
      have hsum := congrArg (fun f : J →₀ ℕ => f j) (Finset.mem_antidiagonal.mp hms_mem)
      simp only [Finsupp.add_apply] at hsum
      have hle_j : (Finsupp.single a 1 : J →₀ ℕ) j ≤ ms.1 j := hms_le' j
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hja : j = a <;> simp [Finsupp.single_apply, hja] at hle_j hsum ⊢ <;> omega
    · intro ns hns
      apply Prod.ext
      · exact hsub_add ns.1
      · rfl
    · intro ms hms
      rw [Finset.mem_filter] at hms
      obtain ⟨-, hms_le⟩ := hms
      have hms_le' : Finsupp.single a (1 : ℕ) ≤ ms.1 := by simpa [P] using hms_le
      apply Prod.ext
      · exact hadd_sub ms.1 hms_le'
      · rfl
    · intro ns hns
      dsimp only
      rw [hsub_add ns.1]
  have hC_bij : ∀ (F : (J →₀ ℕ) → (J →₀ ℕ) → H),
      (∑ ns ∈ Finset.antidiagonal m, F ns.1 ns.2) =
        ∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
          if Finsupp.single a 1 ≤ ms.2 then
            F ms.1 (ms.2 - Finsupp.single a 1) else 0 := by
    intro F
    rw [Finsupp.sum_antidiagonal_swap m (fun x y => F x y)]
    rw [hD_bij (fun x y => F y x)]
    rw [Finsupp.sum_antidiagonal_swap (m + Finsupp.single a 1)
      (fun x y => if Finsupp.single a 1 ≤ x then F y (x - Finsupp.single a 1) else 0)]
  have hw0wθ : w0 = fun j => if Odd (theta j) then (1 : ℤ) else 0 := by
    funext j
    have hj := hoddθ j
    by_cases h : Odd (theta j)
    · simp [w0, hj, h]
    · have hd : decide (Odd (theta j)) = false := decide_eq_false h
      simp [w0, hj, hd, h]
  have hcoeffTheta : ∀ n : J →₀ ℕ,
      fourierLeftBulkCoefficient (fun j => if Odd (theta j) then (1 : ℤ) else 0) a n =
        fourierLeftBulkCoefficient theta a n := by
    intro n
    rw [← hw0wθ]
    exact hcoeff_eq n
  have hcoeff_cast : ∀ n : J →₀ ℕ,
      coeffJ n = ((fourierLeftBulkCoefficient theta a n : ℤ) : Polynomial R₀) := by
    intro n
    dsimp [coeffJ]
    rw [hcoeffTheta n]
  by_cases hmm : ∀ j, odd j = true → m j ≤ 1
  · -- Squarefree target monomial.
    have hsq_theta : ∀ j, Odd (theta j) → m j ≤ 1 := by
      intro j hj
      exact hmm j (by rw [hoddθ j]; exact decide_eq_true hj)
    have e_le_iff : ∀ (n : J →₀ ℕ),
        Finsupp.single a 1 ≤ n ↔ 1 ≤ n a := by
      intro n
      rw [Finsupp.single_le_iff]
    -- Rewrite the two pieces of the derivative using the antidiagonal bijections.
    have hDrewrite :
        (∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
          ((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) •
            (coeffJ ns.1 •
              fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (p ds.1 (ns.1 + Finsupp.single a 1)) ds.2 ns.2 (t - 1)))) =
        ∑ ds ∈ Finset.antidiagonal d,
          ∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
            if Finsupp.single a 1 ≤ ms.1 then
              ((((-1 : ℤ) ^ bulkCrossExp theta (ms.1 - Finsupp.single a 1) ms.2 : ℤ) :
                Polynomial R₀) •
                (coeffJ (ms.1 - Finsupp.single a 1) •
                  fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                    (p ds.1 ms.1) ds.2 ms.2 (t - 1)))
            else 0 := by
      apply Finset.sum_congr rfl
      intro ds _
      rw [hD_bij (fun m1 m2 =>
        ((((-1 : ℤ) ^ bulkCrossExp theta m1 m2 : ℤ) : Polynomial R₀) •
          (coeffJ m1 •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (p ds.1 (m1 + Finsupp.single a 1)) ds.2 m2 (t - 1))))]
      apply Finset.sum_congr rfl
      intro ms _
      by_cases hle : Finsupp.single a 1 ≤ ms.1
      · have hcancel : (ms.1 - Finsupp.single a 1) + Finsupp.single a 1 = ms.1 :=
          tsub_add_cancel_of_le hle
        simp only [if_pos hle, hcancel]
      · simp [hle]
    have hCrewrite :
        (∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
          (((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
            ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀) *
            coeffJ ns.2) •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (p ds.1 ns.1) ds.2 (ns.2 + Finsupp.single a 1) (t - 1))) =
        ∑ ds ∈ Finset.antidiagonal d,
          ∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
            if Finsupp.single a 1 ≤ ms.2 then
              (((((-1 : ℤ) ^ bulkCrossExp theta ms.1 (ms.2 - Finsupp.single a 1) : ℤ) :
                Polynomial R₀) *
                ((bulkDerivSign theta a ms.1 : ℤ) : Polynomial R₀) *
                coeffJ (ms.2 - Finsupp.single a 1)) •
                fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                  (p ds.1 ms.1) ds.2 ms.2 (t - 1))
            else 0 := by
      apply Finset.sum_congr rfl
      intro ds _
      rw [hC_bij (fun m1 m2 =>
        ((((-1 : ℤ) ^ bulkCrossExp theta m1 m2 : ℤ) : Polynomial R₀) *
          ((bulkDerivSign theta a m1 : ℤ) : Polynomial R₀) *
          coeffJ m2) •
          fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (p ds.1 m1) ds.2 (m2 + Finsupp.single a 1) (t - 1))]
      apply Finset.sum_congr rfl
      intro ms _
      by_cases hle : Finsupp.single a 1 ≤ ms.2
      · have hcancel : (ms.2 - Finsupp.single a 1) + Finsupp.single a 1 = ms.2 :=
          tsub_add_cancel_of_le hle
        simp only [if_pos hle, hcancel]
      · simp [hle]
    have hFsceq :
        fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (bulkDerivativeInput theta a q p) d m t =
        fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          Dpart d m t +
        fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          Cpart d m t := by
      have hP_sq : ∀ (ns : (J →₀ ℕ) × (J →₀ ℕ)), ns ∈ Finset.antidiagonal m →
          ∀ j, odd j = true → ns.1 j ≤ 1 := by
        intro ns hns j hj
        have hsum := Finset.mem_antidiagonal.mp hns
        have hle : ns.1 j ≤ m j := by
          rw [← hsum, Finsupp.add_apply]
          exact Nat.le_add_right _ _
        exact le_trans hle (hmm j hj)
      rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          (bulkDerivativeInput theta a q p) d m t hmm,
        fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          Dpart d m t hmm,
        fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          Cpart d m t hmm]
      simp_rw [hKsign, bulkKoszulSign_sort_append]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ds _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ns hns
      rw [hP'_eq ds.1 ns.1 (hP_sq ns hns)]
      rw [fundamentalSolutionPolynomialCoefficient_add]
      rw [smul_add]
    rw [hFsceq, hDpart_FSC d m t hmm, hCpart_FSC d m t hmm]
    rw [hDrewrite, hCrewrite]
    -- Combine the two reindexed pieces termwise with the per-pair derivative identity.
    have hcombine :
        (∑ ds ∈ Finset.antidiagonal d,
          ∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
            if Finsupp.single a 1 ≤ ms.1 then
              ((((-1 : ℤ) ^ bulkCrossExp theta (ms.1 - Finsupp.single a 1) ms.2 : ℤ) :
                Polynomial R₀) •
                (coeffJ (ms.1 - Finsupp.single a 1) •
                  fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                    (p ds.1 ms.1) ds.2 ms.2 (t - 1)))
            else 0) +
        (∑ ds ∈ Finset.antidiagonal d,
          ∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
            if Finsupp.single a 1 ≤ ms.2 then
              (((((-1 : ℤ) ^ bulkCrossExp theta ms.1 (ms.2 - Finsupp.single a 1) : ℤ) :
                Polynomial R₀) *
                ((bulkDerivSign theta a ms.1 : ℤ) : Polynomial R₀) *
                coeffJ (ms.2 - Finsupp.single a 1)) •
                fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                  (p ds.1 ms.1) ds.2 ms.2 (t - 1))
            else 0) =
        ∑ ds ∈ Finset.antidiagonal d,
          ∑ ms ∈ Finset.antidiagonal (m + Finsupp.single a 1),
            (coeffJ m * (((-1 : ℤ) ^ bulkCrossExp theta ms.1 ms.2 : ℤ) : Polynomial R₀)) •
              fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (p ds.1 ms.1) ds.2 ms.2 (t - 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ds _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ms hms
      let fp := fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
        (p ds.1 ms.1) ds.2 ms.2 (t - 1)
      have hmem : ms.1 + ms.2 = m + Finsupp.single a 1 := Finset.mem_antidiagonal.mp hms
      have hbd := bulkDeriv_pair theta a m ms.1 ms.2 hmem hsq_theta
      have hbdA := congrArg (fun z : ℤ => (z : Polynomial R₀)) hbd
      push_cast at hbdA
      rw [hcoeff_cast m, hcoeff_cast (ms.1 - Finsupp.single a 1),
        hcoeff_cast (ms.2 - Finsupp.single a 1)]
      -- Flatten scalar multiplication and compare with the cast of `bulkDeriv_pair`.
      have hgoal :
          (if Finsupp.single a 1 ≤ ms.1 then
              ((((-1 : ℤ) ^ bulkCrossExp theta (ms.1 - Finsupp.single a 1) ms.2 : ℤ) :
                Polynomial R₀) •
                (((fourierLeftBulkCoefficient theta a (ms.1 - Finsupp.single a 1) : ℤ) :
                  Polynomial R₀) • fp))
            else 0) +
          (if Finsupp.single a 1 ≤ ms.2 then
              (((((( -1 : ℤ) ^ bulkCrossExp theta ms.1 (ms.2 - Finsupp.single a 1) : ℤ) :
                Polynomial R₀) *
                ((bulkDerivSign theta a ms.1 : ℤ) : Polynomial R₀)) *
                ((fourierLeftBulkCoefficient theta a (ms.2 - Finsupp.single a 1) : ℤ) :
                  Polynomial R₀)) • fp)
            else 0) =
          ((((fourierLeftBulkCoefficient theta a m : ℤ) : Polynomial R₀) *
            (((-1 : ℤ) ^ bulkCrossExp theta ms.1 ms.2 : ℤ) : Polynomial R₀))) • fp := by
        by_cases h1 : Finsupp.single a 1 ≤ ms.1 <;>
          by_cases h2 : Finsupp.single a 1 ≤ ms.2
        · have hb := hbdA
          simp only [if_pos h1, if_pos h2] at hb ⊢
          simp only [smul_smul, ← add_smul]
          congr 1
          push_cast at hb ⊢
          ring_nf at hb ⊢
          exact hb.symm
        · have hb := hbdA
          simp only [if_pos h1, if_neg h2] at hb ⊢
          simp only [smul_smul, smul_zero, add_zero]
          congr 1
          push_cast at hb ⊢
          ring_nf at hb ⊢
          exact hb.symm
        · have hb := hbdA
          simp only [if_neg h1, if_pos h2] at hb ⊢
          simp only [smul_smul, smul_zero, zero_add]
          congr 1
          push_cast at hb ⊢
          ring_nf at hb ⊢
          exact hb.symm
        · have hb := hbdA
          simp only [if_neg h1, if_neg h2] at hb ⊢
          rw [show ((((fourierLeftBulkCoefficient theta a m : ℤ) : Polynomial R₀) *
            (((-1 : ℤ) ^ bulkCrossExp theta ms.1 ms.2 : ℤ) : Polynomial R₀))) = 0 by
              push_cast at hb ⊢
              ring_nf at hb ⊢
              exact hb]
          simp
      simpa [fp] using hgoal
    rw [hcombine]
    by_cases hmsq : ∀ j, odd j = true →
        (m + (Finsupp.single a (1 : ℕ) : J →₀ ℕ)) j ≤ 1
    · rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
        p d (m + Finsupp.single a 1) (t - 1) hmsq]
      simp_rw [hKsign, bulkKoszulSign_sort_append]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro ds _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro ms _
      rw [← Int.cast_smul_eq_zsmul (Polynomial R₀)]
      rw [smul_smul]
    · have hcoeffm : fourierLeftBulkCoefficient theta a m = 0 := by
        apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
        obtain ⟨j, hj⟩ := not_forall.mp hmsq
        have hoddj : odd j = true := not_imp.mp hj |>.1
        have hmlt : ¬ (m + (Finsupp.single a (1 : ℕ) : J →₀ ℕ)) j ≤ 1 := not_imp.mp hj |>.2
        refine ⟨j, ?_, ?_⟩
        · rw [hoddθ j] at hoddj
          exact of_decide_eq_true hoddj
        · rw [Finsupp.add_apply] at hmlt
          omega
      have hcoeffWθ_m :
          (((fourierLeftBulkCoefficient
            (fun c => if Odd (theta c) then (1 : ℤ) else 0) a m : ℤ) :
            Polynomial R₀)) = 0 := by
        rw [hcoeffTheta m, hcoeffm]
        simp
      have hcoeffJ0 : coeffJ m = 0 := by
        dsimp [coeffJ]
        rw [hcoeffTheta m, hcoeffm]
        simp
      rw [hcoeffWθ_m]
      simp [hcoeffJ0]
  · -- Repeated odd coordinate in `m`.
    have hcoeffm : fourierLeftBulkCoefficient theta a m = 0 := by
      apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
      obtain ⟨j, hj⟩ := not_forall.mp hmm
      have hoddj : odd j = true := not_imp.mp hj |>.1
      have hmlt : ¬ m j ≤ 1 := not_imp.mp hj |>.2
      refine ⟨j, ?_, ?_⟩
      · rw [hoddθ j] at hoddj
        exact of_decide_eq_true hoddj
      · have hle : m j ≤ m j + Finsupp.single a 1 j := Nat.le_add_right _ _
        omega
    have hcoeffWθ_m :
        (((fourierLeftBulkCoefficient
          (fun c => if Odd (theta c) then (1 : ℤ) else 0) a m : ℤ) :
          Polynomial R₀)) = 0 := by
      rw [hcoeffTheta m, hcoeffm]
      simp
    rw [hcoeffWθ_m, zero_smul]
    symm
    apply fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree
    intro hs
    exact hmm hs

end HodgeAtoms
