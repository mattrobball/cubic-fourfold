module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.input
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.input.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_bulk_step

public section

namespace HodgeAtoms

/-- If the differential equation in a curve direction holds for every constant basis section,
then the derivative of the tangent coefficients of any input `p` in that direction is the
family of tangent coefficients of `divisorDerivativeInput`. -/
theorem fundamentalSolutionTangentCoefficient_divisor_derivative_of_qde
    {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (theta : J → ℤ) (hodd : ∀ j, odd j = decide (Odd (theta j)))
    (c : D → A) (hc0 : c 0 = 0) (hcadd : ∀ x y, c (x + y) = c x + c y) (X : H →ₗ[A] H)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (hq0 : ∀ i d m u, q i d m u ≠ 0 → u.2 = 0)
    (hqde : ∀ (i : I) (d : D) (m : J →₀ ℕ) (j : ℕ), (∀ k, odd k = true → m k ≤ 1) →
      c d • genusZeroFundamentalSolution pairing bulk odd correlator (basis i) (basisOdd i)
          d m (j + 1) +
        X (genusZeroFundamentalSolution pairing bulk odd correlator (basis i) (basisOdd i) d m j) =
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        (q i) d m (-(j : ℤ)))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) (t : ℤ) :
    c d • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          p d m (t - 1) +
        X (fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd p d m t) =
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        (divisorDerivativeInput theta c q p) d m t := by
  classical
  -- The coefficient function used in the fundamental solution expansion and its parity.
  let w0 : J → ℤ := fun j => if odd j then (1 : ℤ) else 0
  have hOdd0 : ∀ j, Odd (w0 j) ↔ Odd (theta j) := by
    intro j
    have hj := hodd j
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
  -- Local shift and scalar helpers on input polynomials.
  let shiftBy : ℕ → ((I × ℕ) →₀ A) → ((I × ℕ) →₀ A) :=
    fun z v => v.mapDomain (fun u : I × ℕ => (u.1, u.2 + z))
  let scale : A → ((I × ℕ) →₀ A) → ((I × ℕ) →₀ A) :=
    fun c' v => v.mapRange (fun c'' => c' * c'') (mul_zero c')
  have hA_smul : ∀ (c' : A) (v : (I × ℕ) →₀ A), c' • v = scale c' v := by
    intro c' v
    ext u
    simp [scale, Finsupp.mapRange_apply, smul_eq_mul]
  have hZ_smul : ∀ (n : ℤ) (v : (I × ℕ) →₀ A), (n : ℤ) • v = scale ((n : A)) v := by
    intro n v
    ext u
    simp [scale, Finsupp.mapRange_apply]
  have hFP_shift : ∀ (z : ℕ) (v : (I × ℕ) →₀ A) (d2 : D) (m2 : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (shiftBy z v) d2 m2 i =
        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          v d2 m2 (i - z) := by
    intro z v d2 m2 i
    unfold shiftBy fundamentalSolutionPolynomialCoefficient
    rw [Finsupp.sum_mapDomain_index]
    · apply Finsupp.sum_congr
      intro term c'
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
  have hFP_scale : ∀ (c' : A) (v : (I × ℕ) →₀ A)
      (d2 : D) (m2 : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (scale c' v) d2 m2 i =
        c' • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          v d2 m2 i := by
    intro c' v d2 m2 i
    exact fundamentalSolutionPolynomialCoefficient_smul pairing bulk odd correlator basis basisOdd
      c' v d2 m2 i
  have hFP_zsmul : ∀ (n : ℤ) (v : (I × ℕ) →₀ A) (d2 : D) (m2 : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          ((n : ℤ) • v) d2 m2 i =
        ((n : A)) • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
          basis basisOdd v d2 m2 i := by
    intro n v d2 m2 i
    rw [hZ_smul, hFP_scale]
  -- The convolution input: `p` against the shifted products with `q`.
  let conv (d1 : D) (m1 : J →₀ ℕ) (d2 : D) (m2 : J →₀ ℕ) : (I × ℕ) →₀ A :=
    (p d1 m1).sum fun term x => scale x (shiftBy term.2 (q term.1 d2 m2))
  have hFP_conv : ∀ (d1 : D) (m1 : J →₀ ℕ) (dq : D) (mq : J →₀ ℕ)
      (dT : D) (mT : J →₀ ℕ) (i : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (conv d1 m1 dq mq) dT mT i =
        (p d1 m1).sum fun term x =>
          x • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (q term.1 dq mq) dT mT (i - (term.2 : ℤ)) := by
    intro d1 m1 dq mq dT mT i
    rw [show conv d1 m1 dq mq =
      ∑ term ∈ (p d1 m1).support, scale (p d1 m1 term) (shiftBy term.2 (q term.1 dq mq)) by
        simp [conv, Finsupp.sum]]
    have hsum : fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
        (∑ term ∈ (p d1 m1).support, scale (p d1 m1 term) (shiftBy term.2 (q term.1 dq mq))) dT mT i =
        ∑ term ∈ (p d1 m1).support,
          fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (scale (p d1 m1 term) (shiftBy term.2 (q term.1 dq mq))) dT mT i := by
      induction (p d1 m1).support using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        unfold fundamentalSolutionPolynomialCoefficient
        simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx,
          fundamentalSolutionPolynomialCoefficient_add, ih]
    refine hsum.trans ?_
    rw [show (p d1 m1).sum (fun term x =>
        x • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (q term.1 dq mq) dT mT (i - (term.2 : ℤ))) =
      ∑ term ∈ (p d1 m1).support, (p d1 m1 term) •
        fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (q term.1 dq mq) dT mT (i - (term.2 : ℤ)) by
        simp [Finsupp.sum]]
    apply Finset.sum_congr rfl
    intro term _
    rw [hFP_scale, hFP_shift]
  -- The two pieces of the input.
  let Dpart : D → (J →₀ ℕ) → (I × ℕ) →₀ A := fun dd nn => scale (c dd) (shiftBy 1 (p dd nn))
  let Cpart : D → (J →₀ ℕ) → (I × ℕ) →₀ A := fun dd nn =>
    ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal nn,
      ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) • conv ds.1 ns.1 ds.2 ns.2
  have hmapDomain_smul : ∀ (a : A) (v : (I × ℕ) →₀ A) (f : I × ℕ → I × ℕ),
      (a • v).mapDomain f = scale a (v.mapDomain f) := by
    intro a v f
    have hsub : (a • v).support ⊆ v.support := by
      intro u hu
      rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at hu
      rw [Finsupp.mem_support_iff]
      intro h
      exact hu (by rw [h, mul_zero])
    ext b
    show (a • v).mapDomain f b = scale a (v.mapDomain f) b
    show (a • v).mapDomain f b = (v.mapDomain f).mapRange (fun c'' => a * c'') (mul_zero a) b
    rw [Finsupp.mapDomain_apply, Finsupp.mapRange_apply, Finsupp.mapDomain_apply]
    simp only [Finsupp.sum]
    rw [Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases hb : f u = b
      · subst hb
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' hb, Finsupp.single_eq_of_ne' hb, mul_zero]
    · intro u _ hu
      have hz : (a • v) u = 0 := Finsupp.notMem_support_iff.1 hu
      rw [hz, Finsupp.single_zero]
      simp
  have hP'_eq : ∀ (dd : D) (nn : J →₀ ℕ),
      (∀ j, odd j = true → nn j ≤ 1) →
      divisorDerivativeInput theta c q p dd nn = Dpart dd nn + Cpart dd nn := by
    intro dd nn hsq
    rw [divisorDerivativeInput_apply]
    have hcond : ¬ ∃ j, Odd (theta j) ∧ 1 < nn j := by
      rintro ⟨j, hj, hlt⟩
      have hjt : odd j = true := by
        rw [hodd j]; exact decide_eq_true hj
      exact (Nat.not_lt.mpr (hsq j hjt)) hlt
    rw [if_neg hcond]
    have hfirst : c dd • (p dd nn).mapDomain (fun u => (u.1, u.2 + 1)) = Dpart dd nn := by
      show c dd • (p dd nn).mapDomain (fun u => (u.1, u.2 + 1)) =
        scale (c dd) ((p dd nn).mapDomain (fun u => (u.1, u.2 + 1)))
      rw [hA_smul]
    have hsum : ∀ (ds : D × D) (ns : (J →₀ ℕ) × (J →₀ ℕ)),
        (((p ds.1 ns.1).sum fun term a =>
          (a • q term.1 ds.2 ns.2).mapDomain (fun u => (u.1, u.2 + term.2))) : (I × ℕ) →₀ A) =
        conv ds.1 ns.1 ds.2 ns.2 := by
      intro ds ns
      apply Finsupp.sum_congr
      intro term _
      exact hmapDomain_smul (p ds.1 ns.1 term) (q term.1 ds.2 ns.2)
        (fun u => (u.1, u.2 + term.2))
    rw [hfirst]
    apply congrArg (Dpart dd nn + ·)
    refine Finset.sum_congr rfl (fun ds _ => Finset.sum_congr rfl (fun ns _ => ?_))
    exact congrArg _ (hsum ds ns)
  -- A basis input supported at the origin.
  have hFP_single : ∀ (ii : I) (dT : D) (mT : J →₀ ℕ) (ss : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (Finsupp.single (ii, (0 : ℕ)) (1 : A)) dT mT ss =
        if ss ≤ 0 then
          (1 : A) • genusZeroFundamentalSolution pairing bulk odd correlator
            (basis ii) (basisOdd ii) dT mT (-ss).toNat
        else 0 := by
    intro ii dT mT ss
    unfold fundamentalSolutionPolynomialCoefficient
    rw [Finsupp.sum_single_index]
    · simp only [Nat.cast_zero]
      by_cases hs : ss ≤ 0
      · rw [if_pos hs, if_pos hs]
        simp only [one_smul]
        congr 1
        rw [zero_sub]
      · rw [if_neg hs, if_neg hs]
    · simp
  have hFP_expand_single : ∀ (v : (I × ℕ) →₀ A) (dT : D)
      (mT : J →₀ ℕ) (ss : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          v dT mT ss =
        v.sum fun term x =>
          x • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (Finsupp.single (term.1, (0 : ℕ)) (1 : A)) dT mT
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
  have hFP_apply : ∀ (v : (I × ℕ) →₀ A) (dT : D) (mT : J →₀ ℕ) (ss : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
        v dT mT ss =
        v.sum fun term x =>
          if (ss - (term.2 : ℤ)) ≤ 0 then
            x • genusZeroFundamentalSolution pairing bulk odd correlator (basis term.1)
              (basisOdd term.1) dT mT (-(ss - (term.2 : ℤ))).toNat
          else 0 := by
    intro v dT mT ss
    rw [hFP_expand_single v dT mT ss]
    apply Finsupp.sum_congr
    intro term _
    rw [hFP_single term.1 dT mT (ss - (term.2 : ℤ))]
    by_cases h : (ss - (term.2 : ℤ)) ≤ 0
    · rw [if_pos h, if_pos h, smul_smul, mul_one]
    · rw [if_neg h, if_neg h, smul_zero]
  -- The quantum differential equation in direction `d2`, combined with the linearity
  -- of `X`, rewrites one mono-term of the input as one mono-term of the derivative.
  have hstar : ∀ (i' : I) (d2 : D) (m2 : J →₀ ℕ) (z' : ℕ) (a : A),
      (∀ k, odd k = true → m2 k ≤ 1) →
      c d2 • (if (t - 1) - (z' : ℤ) ≤ 0 then
            a • genusZeroFundamentalSolution pairing bulk odd correlator (basis i')
              (basisOdd i') d2 m2 (-((t - 1) - (z' : ℤ))).toNat
          else 0) +
        X (if t - (z' : ℤ) ≤ 0 then
            a • genusZeroFundamentalSolution pairing bulk odd correlator (basis i')
              (basisOdd i') d2 m2 (-(t - (z' : ℤ))).toNat
          else 0) =
      if (t - (z' : ℤ)) ≤ 0 then
        a • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (q i') d2 m2 (t - (z' : ℤ))
      else 0 := by
    intro i' d2 m2 z' a hm2
    by_cases ht : t ≤ (z' : ℤ)
    · have hts : (t - (z' : ℤ)) ≤ 0 := by omega
      conv_rhs => rw [if_pos hts]
      have h1 : (t - 1) - (z' : ℤ) ≤ 0 := by omega
      rw [if_pos hts, if_pos h1]
      set j : ℕ := ((z' : ℤ) - t).toNat with hj_def
      have hj : ((j : ℕ) : ℤ) = (z' : ℤ) - t := by
        rw [hj_def]
        exact Int.toNat_of_nonneg (sub_nonneg.2 ht)
      have hXarg : (-(t - (z' : ℤ))).toNat = j := by
        have h' : -(t - (z' : ℤ)) = ((j : ℕ) : ℤ) := by rw [hj]; ring
        rw [h', Int.toNat_natCast]
      have hcAarg : (-((t - 1) - (z' : ℤ))).toNat = j + 1 := by
        have h' : -((t - 1) - (z' : ℤ)) = (((j + 1 : ℕ)) : ℤ) := by
          push_cast
          rw [hj]
          ring
        rw [h', Int.toNat_natCast]
      rw [hXarg, hcAarg]
      have hq := hqde i' d2 m2 j hm2
      rw [smul_comm (c d2) a, map_smul X a]
      rw [← smul_add]
      rw [hq]
      congr 1
      congr 1
      rw [hj]
      ring
    · have hts : ¬ (t - (z' : ℤ)) ≤ 0 := by omega
      simp only [if_neg hts, map_zero, add_zero]
      by_cases h2 : t = (z' : ℤ) + 1
      · have h1 : (t - 1) - (z' : ℤ) ≤ 0 := by rw [h2]; omega
        rw [if_pos h1]
        have h0 : (-((t - 1) - (z' : ℤ))).toNat = 0 := by rw [h2]; simp
        rw [h0]
        have hS0 : genusZeroFundamentalSolution pairing bulk odd correlator (basis i')
            (basisOdd i') d2 m2 0 =
            (if d2 = 0 ∧ m2 = 0 then basis i' else 0) := rfl
        rw [hS0]
        by_cases hdm : d2 = 0 ∧ m2 = 0
        · obtain ⟨rfl, rfl⟩ := hdm
          rw [if_pos ⟨rfl, rfl⟩, hc0, zero_smul]
        · rw [if_neg hdm, smul_zero, smul_zero]
      · have h1 : ¬ (t - 1) - (z' : ℤ) ≤ 0 := by
          intro hcon
          exact h2 (by omega)
        rw [if_neg h1, smul_zero]
  -- A general `q`-input has no support at loop level `≥ 0`.
  have hP_q_zero : ∀ (i : I) (dT : D) (mT : J →₀ ℕ) (dP : D) (mP : J →₀ ℕ) (ss : ℤ),
      0 < ss →
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
        (q i dT mT) dP mP ss = 0 := by
    intro i dT mT dP mP ss hs
    apply fundamentalSolutionPolynomialCoefficient_above
    intro term hterm
    rw [Finsupp.mem_support_iff] at hterm
    have hz := hq0 i dT mT term hterm
    rw [hz]
    simpa using hs
  -- The tangent coefficient of a `q`-input at a positive degree vanishes too.
  have hM_q_zero : ∀ (i : I) (d2 : D) (m2 : J →₀ ℕ) (ss : ℤ),
      (∀ k, odd k = true → m2 k ≤ 1) → 0 < ss →
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        (q i) d2 m2 ss = 0 := by
    intro i d2 m2 ss hsq hs
    rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
      (q i) d2 m2 ss hsq]
    refine Finset.sum_eq_zero fun ds _ => ?_
    refine Finset.sum_eq_zero fun ns _ => ?_
    rw [hP_q_zero i ds.1 ns.1 ds.2 ns.2 ss hs, smul_zero]
  -- The guard produced by `hstar` may be dropped.
  have hleaf : ∀ (x : A) (i' : I) (d2 : D) (m2 : J →₀ ℕ) (z' : ℕ),
      (∀ k, odd k = true → m2 k ≤ 1) →
      (if (t - (z' : ℤ)) ≤ 0 then
        x • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (q i') d2 m2 (t - (z' : ℤ))
      else 0) =
      x • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        (q i') d2 m2 (t - (z' : ℤ)) := by
    intro x i' d2 m2 z' hm2
    by_cases h : (t - (z' : ℤ)) ≤ 0
    · rw [if_pos h]
    · have hpos : 0 < t - (z' : ℤ) := by omega
      rw [if_neg h, hM_q_zero i' d2 m2 (t - (z' : ℤ)) hm2 hpos, smul_zero]
  -- Expanding a `Cpart` polynomial coefficient into its signed monomial sum.
  have hCpart_expand : ∀ (dd : D) (nn : J →₀ ℕ) (dT : D) (mT : J →₀ ℕ) (ii : ℤ),
      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
          (Cpart dd nn) dT mT ii =
        ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal nn,
          (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : A) •
            ((p ds.1 ns.1).sum fun term c =>
              c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (q term.1 ds.2 ns.2) dT mT (ii - (term.2 : ℤ))) := by
    intro dd nn dT mT ii
    show fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
        (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal nn,
          ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) • conv ds.1 ns.1 ds.2 ns.2) dT mT ii = _
    have hsum : fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
        (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal nn,
          ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) • conv ds.1 ns.1 ds.2 ns.2) dT mT ii =
        ∑ ds ∈ Finset.antidiagonal dd,
          fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (∑ ns ∈ Finset.antidiagonal nn,
              ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) • conv ds.1 ns.1 ds.2 ns.2) dT mT ii := by
      induction (Finset.antidiagonal dd) using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        unfold fundamentalSolutionPolynomialCoefficient
        simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx,
          fundamentalSolutionPolynomialCoefficient_add, ih]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro ds _
    have hsum2 : fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
        (∑ ns ∈ Finset.antidiagonal nn,
          ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) • conv ds.1 ns.1 ds.2 ns.2) dT mT ii =
        ∑ ns ∈ Finset.antidiagonal nn,
          fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) • conv ds.1 ns.1 ds.2 ns.2) dT mT ii := by
      induction (Finset.antidiagonal nn) using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        unfold fundamentalSolutionPolynomialCoefficient
        simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx,
          fundamentalSolutionPolynomialCoefficient_add, ih]
    rw [hsum2]
    apply Finset.sum_congr rfl
    intro ns _
    rw [hFP_zsmul]
    rw [hFP_conv]
  -- The tangent coefficient of `Dpart`: the diagonal piece of the split.
  have hDpart_FSC : ∀ (dd : D) (mm : J →₀ ℕ) (tt : ℤ),
      (∀ j, odd j = true → mm j ≤ 1) →
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          Dpart dd mm tt =
        ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : A) •
            (c ds.1 •
              fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (p ds.1 ns.1) ds.2 ns.2 (tt - 1)) := by
    intro dd mm tt hsq
    rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
      Dpart dd mm tt hsq]
    simp_rw [hKsign, bulkKoszulSign_sort_append]
    simp_rw [← Int.cast_smul_eq_zsmul A]
    apply Finset.sum_congr rfl
    intro ds _
    apply Finset.sum_congr rfl
    intro ns _
    have hD : Dpart ds.1 ns.1 = scale (c ds.1) (shiftBy 1 (p ds.1 ns.1)) := rfl
    rw [hD, hFP_scale, hFP_shift]
    rfl
  -- The tangent coefficient of `Cpart`: the convolution piece of the split.
  have hCp : ∀ (dd : D) (mm : J →₀ ℕ) (tt : ℤ),
      (∀ j, odd j = true → mm j ≤ 1) →
      fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          Cpart dd mm tt =
        ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : A) •
            ((p ds.1 ns.1).sum fun term c =>
              c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ))) := by
    intro dd mm tt hsq
    rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
      Cpart dd mm tt hsq]
    simp_rw [hKsign, bulkKoszulSign_sort_append]
    simp_rw [← Int.cast_smul_eq_zsmul A]
    let signA : (J →₀ ℕ) → (J →₀ ℕ) → A := fun m₁ m₂ =>
      (((-1 : ℤ) ^ bulkCrossExp theta m₁ m₂ : ℤ) : A)
    let G : D → D → D → (J →₀ ℕ) → (J →₀ ℕ) → (J →₀ ℕ) → H :=
      fun dp dq dM mp mq mM =>
        (signA (mp + mq) mM * signA mp mq) •
          ((p dp mp).sum fun term c =>
            c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1 dq mq) dM mM (tt - (term.2 : ℤ)))
    have hLcanon :
        (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : A) •
            fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (Cpart ds.1 ns.1) ds.2 ns.2 tt) =
          ∑ uD ∈ Finset.antidiagonal dd, ∑ eD ∈ Finset.antidiagonal uD.2,
            ∑ uM ∈ Finset.antidiagonal mm, ∑ eM ∈ Finset.antidiagonal uM.2,
              G uD.1 eD.1 eD.2 uM.1 eM.1 eM.2 := by
      have hstep1 : ∀ (ds : D × D) (ns : (J →₀ ℕ) × (J →₀ ℕ)),
          (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : A) •
            (∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              signA ns'.1 ns'.2 •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ)))) =
            ∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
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
            (((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : A) •
              fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
                (Cpart ds.1 ns.1) ds.2 ns.2 tt) =
          ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
            ∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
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
      have hcurve_outer :
          (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
            ∑ ds' ∈ Finset.antidiagonal ds.1, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ)))) =
          ∑ ds ∈ Finset.antidiagonal dd, ∑ ds' ∈ Finset.antidiagonal ds.1,
            ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ))) := by
        apply Finset.sum_congr rfl
        intro ds _
        rw [Finset.sum_comm]
      rw [hcurve_outer]
      have hcurve_reindex :
          (∑ ds ∈ Finset.antidiagonal dd, ∑ ds' ∈ Finset.antidiagonal ds.1,
            ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
                ((p ds'.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 ds'.2 ns'.2) ds.2 ns.2
                    (tt - (term.2 : ℤ)))) =
          ∑ uD ∈ Finset.antidiagonal dd, ∑ eD ∈ Finset.antidiagonal uD.2,
            ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
              (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
                ((p uD.1 ns'.1).sum fun term c =>
                  c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                    basis basisOdd (q term.1 eD.1 ns'.2) eD.2 ns.2
                    (tt - (term.2 : ℤ))) := by
        refine Eq.trans ?_ (Finset.sum_congr rfl fun uD _ =>
          Finset.sum_congr rfl fun eD _ => rfl)
        exact sum_antidiagonal_triple dd (fun dp dq dM =>
          ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
            (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
              ((p dp ns'.1).sum fun term c =>
                c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                  basis basisOdd (q term.1 dq ns'.2) dM ns.2
                  (tt - (term.2 : ℤ))))
      rw [hcurve_reindex]
      apply Finset.sum_congr rfl
      intro uD _
      apply Finset.sum_congr rfl
      intro eD _
      have hbulk_outer :
          (∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
            (signA ns.1 ns.2 * signA ns'.1 ns'.2) •
              ((p uD.1 ns'.1).sum fun term c =>
                c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                  basis basisOdd (q term.1 eD.1 ns'.2) eD.2 ns.2
                  (tt - (term.2 : ℤ)))) =
          ∑ ns ∈ Finset.antidiagonal mm, ∑ ns' ∈ Finset.antidiagonal ns.1,
            (signA (ns'.1 + ns'.2) ns.2 * signA ns'.1 ns'.2) •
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
        (signA (mp + mq) mM * signA mp mq) •
          ((p uD.1 mp).sum fun term c =>
            c • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1 eD.1 mq) eD.2 mM (tt - (term.2 : ℤ))))).trans ?_
      apply Finset.sum_congr rfl
      intro uM _
      apply Finset.sum_congr rfl
      intro eM _
      rfl
    rw [hLcanon]
    have hRcanon :
        (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
          signA ns.1 ns.2 •
            ((p ds.1 ns.1).sum fun term c =>
              c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)))) =
          ∑ uD ∈ Finset.antidiagonal dd, ∑ eD ∈ Finset.antidiagonal uD.2,
            ∑ uM ∈ Finset.antidiagonal mm, ∑ eM ∈ Finset.antidiagonal uM.2,
              signA uM.1 uM.2 •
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
        exact le_trans hle (hsq j hj)
      have hleafQ : ∀ (ds : D × D) (ns : (J →₀ ℕ) × (J →₀ ℕ))
          (hns : ns ∈ Finset.antidiagonal mm) (term : I × ℕ) (c : A),
          c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)) =
            ∑ eD ∈ Finset.antidiagonal ds.2, ∑ eM ∈ Finset.antidiagonal ns.2,
              c • signA eM.1 eM.2 •
                fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                  basis basisOdd (q term.1 eD.1 eM.1) eD.2 eM.2 (tt - (term.2 : ℤ)) := by
        intro ds ns hns term c
        rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ))
          (hsq_of_mem (Finset.mem_antidiagonal.mp hns))]
        dsimp only
        simp_rw [hKsign, bulkKoszulSign_sort_append]
        simp_rw [← Int.cast_smul_eq_zsmul A]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro eD _
        rw [Finset.smul_sum]
      have hLexpand :
          (∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
            signA ns.1 ns.2 •
              ((p ds.1 ns.1).sum fun term c =>
                c • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                  (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)))) =
            ∑ ds ∈ Finset.antidiagonal dd, ∑ ns ∈ Finset.antidiagonal mm,
              ∑ eD ∈ Finset.antidiagonal ds.2, ∑ eM ∈ Finset.antidiagonal ns.2,
                ∑ term ∈ (p ds.1 ns.1).support,
                  signA ns.1 ns.2 •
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
        have hinner :
            (∑ term ∈ (p ds.1 ns.1).support,
              signA ns.1 ns.2 •
                ((p ds.1 ns.1 term) •
                  fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
                    (q term.1) ds.2 ns.2 (tt - (term.2 : ℤ)))) =
            ∑ term ∈ (p ds.1 ns.1).support,
              ∑ eD ∈ Finset.antidiagonal ds.2, ∑ eM ∈ Finset.antidiagonal ns.2,
                signA ns.1 ns.2 •
                  ((p ds.1 ns.1 term) •
                    (signA eM.1 eM.2 •
                      fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator
                        basis basisOdd (q term.1 eD.1 eM.1) eD.2 eM.2
                        (tt - (term.2 : ℤ)))) := by
          apply Finset.sum_congr rfl
          intro term _
          rw [hleafQ ds ns hns term (p ds.1 ns.1 term)]
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro eD _
          rw [Finset.smul_sum]
        rw [hinner]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro eD _
        rw [Finset.sum_comm]
      rw [hLexpand]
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
    apply Finset.sum_congr rfl
    intro uD _
    apply Finset.sum_congr rfl
    intro eD _
    apply Finset.sum_congr rfl
    intro uM huM
    apply Finset.sum_congr rfl
    intro eM heM
    have hsum : eM.1 + eM.2 = uM.2 := Finset.mem_antidiagonal.mp heM
    have huM2 : uM.2 = eM.1 + eM.2 := hsum.symm
    have hspinZ : ((-1 : ℤ) ^ bulkCrossExp theta (uM.1 + eM.1) eM.2) *
          ((-1 : ℤ) ^ bulkCrossExp theta uM.1 eM.1) =
        ((-1 : ℤ) ^ bulkCrossExp theta uM.1 (eM.1 + eM.2)) *
          ((-1 : ℤ) ^ bulkCrossExp theta eM.1 eM.2) := by
      rw [bulkCrossExp_add_left theta uM.1 eM.1 eM.2,
        bulkCrossExp_add_right theta uM.1 eM.1 eM.2]
      simp_rw [pow_add]
      ring
    have hspin : signA (uM.1 + eM.1) eM.2 * signA uM.1 eM.1 =
        signA uM.1 uM.2 * signA eM.1 eM.2 := by
      dsimp only [signA]
      rw [huM2]
      have h := congrArg (fun n : ℤ => (n : A)) hspinZ
      rw [Int.cast_mul, Int.cast_mul] at h
      exact h
    dsimp only [G]
    simp_rw [Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro term _
    simp only [smul_smul]
    congr 1
    rw [hspin]
    ring
  by_cases hmm : ∀ j, odd j = true → m j ≤ 1
  · -- Squarefree target monomial.
    have hsq1 : ∀ (ns : (J →₀ ℕ) × (J →₀ ℕ)), ns ∈ Finset.antidiagonal m →
        ∀ j, odd j = true → ns.1 j ≤ 1 := by
      intro ns hns j hj
      have hle : ns.1 j ≤ m j := by
        rw [← Finset.mem_antidiagonal.mp hns, Finsupp.add_apply]
        exact Nat.le_add_right _ _
      exact le_trans hle (hmm j hj)
    have hsq2 : ∀ (ns : (J →₀ ℕ) × (J →₀ ℕ)), ns ∈ Finset.antidiagonal m →
        ∀ j, odd j = true → ns.2 j ≤ 1 := by
      intro ns hns j hj
      have hle : ns.2 j ≤ m j := by
        rw [← Finset.mem_antidiagonal.mp hns, Finsupp.add_apply]
        exact Nat.le_add_left _ _
      exact le_trans hle (hmm j hj)
    have hcomb : ∀ (ds : D × D) (ns : (J →₀ ℕ) × (J →₀ ℕ))
        (hns : ns ∈ Finset.antidiagonal m),
        c ds.2 • fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (p ds.1 ns.1) ds.2 ns.2 (t - 1) +
          X (fundamentalSolutionPolynomialCoefficient pairing bulk odd correlator basis basisOdd
            (p ds.1 ns.1) ds.2 ns.2 t) =
          (p ds.1 ns.1).sum fun term c' =>
            c' • fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
              (q term.1) ds.2 ns.2 (t - (term.2 : ℤ)) := by
      intro ds ns hns
      rw [hFP_apply (p ds.1 ns.1) ds.2 ns.2 (t - 1), hFP_apply (p ds.1 ns.1) ds.2 ns.2 t]
      simp_rw [Finsupp.sum]
      rw [map_sum]
      rw [Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro term _
      rw [hstar (term.1) ds.2 ns.2 term.2 (p ds.1 ns.1 term) (hsq2 ns hns)]
      exact hleaf _ _ _ _ _ (hsq2 ns hns)
    have hFsceq :
        fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          (divisorDerivativeInput theta c q p) d m t =
        fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          Dpart d m t +
        fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
          Cpart d m t := by
      rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          (divisorDerivativeInput theta c q p) d m t hmm,
        fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          Dpart d m t hmm,
        fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
          Cpart d m t hmm]
      simp_rw [hKsign, bulkKoszulSign_sort_append]
      simp_rw [← Int.cast_smul_eq_zsmul A]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ds _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ns hns
      rw [hP'_eq ds.1 ns.1 (hsq1 ns hns)]
      rw [fundamentalSolutionPolynomialCoefficient_add]
      rw [smul_add]
    rw [hFsceq, hDpart_FSC d m t hmm, hCp d m t hmm]
    rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
        p d m (t - 1) hmm,
      fundamentalSolutionTangentCoefficient_eq_sum pairing bulk odd correlator basis basisOdd
        p d m t hmm]
    simp_rw [hKsign, bulkKoszulSign_sort_append]
    simp_rw [← Int.cast_smul_eq_zsmul A]
    simp_rw [Finset.smul_sum]
    simp_rw [map_sum]
    simp_rw [map_smul]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ds hnsd
    apply Finset.sum_congr rfl
    intro ns hnsm
    have hd_eq : d = ds.1 + ds.2 := (Finset.mem_antidiagonal.mp hnsd).symm
    have hcid : c d = c ds.1 + c ds.2 := by rw [hd_eq]; exact hcadd ds.1 ds.2
    rw [hcid]
    rw [add_smul (c ds.1) (c ds.2) _]
    rw [smul_comm (c ds.1)]
    rw [smul_comm (c ds.2)]
    rw [add_assoc]
    congr 1
    rw [← smul_add]
    rw [hcomb ds ns hnsm]
  · -- Repeated odd coordinate in `m`: both sides vanish.
    have h1 : fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        p d m (t - 1) = 0 :=
      fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing
        bulk odd correlator basis basisOdd p d m (t - 1) hmm
    have h2 : fundamentalSolutionTangentCoefficient pairing bulk odd correlator basis basisOdd
        p d m t = 0 :=
      fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing
        bulk odd correlator basis basisOdd p d m t hmm
    rw [h1, h2, smul_zero, map_zero, add_zero]
    exact (fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing
      bulk odd correlator basis basisOdd (divisorDerivativeInput theta c q p) d m t hmm).symm

end HodgeAtoms
