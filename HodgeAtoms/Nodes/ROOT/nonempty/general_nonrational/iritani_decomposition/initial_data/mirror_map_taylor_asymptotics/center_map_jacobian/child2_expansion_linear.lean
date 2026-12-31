module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Expansions at inverse `λ = 0` are compatible with complex linear combinations: if each
localized class `x i n` has the expansion `e i n`, then for a finitely supported family `c`
of complex polynomials, the combination of the `x i n` with the coefficients of `c i` at
`λ^n` has as expansion the same combination of the `e i n`. Route: clear by the product
of the finitely many denominators (central, with unit leading coefficient) and add the
cleared numerators; the zero class has the expansion `0` with denominator `1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_linear"]
theorem centerInverseLambdaExpansion_finsuppSum (F : Type) [TopologicalSpace F] (N : ℕ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (c : Fin N →₀ Polynomial ℂ) (x : Fin N → ℕ → LocalizedBorelLoopCohomology F ℂ)
      (e : Fin N → ℕ → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ i n, CenterInverseLambdaExpansion F (x i n) (e i n)) →
      CenterInverseLambdaExpansion F
        (c.sum fun i p => p.sum fun n a => a • x i n)
        (c.sum fun i p => p.sum fun n a => a • e i n) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro c x e h
  have hval_mul : ∀ q₁ q₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (q₁ * q₂).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        q₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          q₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
    intro q₁ q₂
    have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
      intro a
      rw [localizedLambda_def]
      exact (Algebra.commutes (MvPolynomial.X true)
        (fixedDivisorBorelLaurentEvaluation F a)).symm
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf (q₁ * q₂),
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₁,
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₂, map_mul]
  have hev_alg : ∀ a : ℂ, fixedDivisorBorelLaurentEvaluation F
      (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a) =
        algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) a := by
    intro a
    have h1 : algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a =
        LaurentPolynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) a) := rfl
    rw [h1, (fixedDivisorBorelLaurentEvaluation_spec F).1]
    exact (embedOrdinaryToLocalized F).commutes a
  have hzero : CenterInverseLambdaExpansion F 0 0 := by
    refine (centerInverseLambdaExpansion_iff F 0 0).mpr ⟨1, 0, ?_, ?_, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff_one]
      exact isUnit_one
    · simp
    · simp
    · intro n
      rw [Polynomial.map_one]
      simp [Polynomial.sum_def]
  have hsmul : ∀ (a : ℂ) (y : LocalizedBorelLoopCohomology F ℂ)
      (s : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F y s →
        CenterInverseLambdaExpansion F (a • y) (a • s) := by
    intro a y s hy
    obtain ⟨t, p, hlead, hunit, hval, hcoeff⟩ :=
      (centerInverseLambdaExpansion_iff F y s).mp hy
    have hunit' : IsUnit ((t.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) := hunit
    have hval' : (t.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * y =
        p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := hval
    have hcoeff' : ∀ n : ℤ, (t.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
          (fun k d => d * s.coeff (n + k)) =
        if n ≤ 0 then p.coeff (-n).toNat else 0 := hcoeff
    refine (centerInverseLambdaExpansion_iff F (a • y) (a • s)).mpr
      ⟨t, Polynomial.C (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a) * p,
        hlead, hunit', ?_, ?_⟩
    · rw [hval_mul, Polynomial.eval₂_C, hev_alg, ← hval', Algebra.smul_def a y,
        ← mul_assoc, ← mul_assoc, ← Algebra.commutes a _]
    · intro n
      have hterm : ∀ (k : ℕ) (d : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
          d * (a • s).coeff (n + (k : ℤ)) =
            algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a *
              (d * s.coeff (n + (k : ℤ))) := by
        intro k d
        calc d * (a • s).coeff (n + (k : ℤ)) =
            d * (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a *
              s.coeff (n + (k : ℤ))) := by
              rw [HahnSeries.coeff_smul, Algebra.smul_def]
          _ = algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a *
              (d * s.coeff (n + (k : ℤ))) := by
              rw [← mul_assoc, ← Algebra.commutes a d, mul_assoc]
      have hsum : (t.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
            (fun k d => d * (a • s).coeff (n + k)) =
          algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a *
            (t.map (Subalgebra.center ℂ
              (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
              (fun k d => d * s.coeff (n + k)) := by
        rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => hterm k _
      rw [hsum, hcoeff' n]
      by_cases hn : n ≤ 0 <;> simp [hn, Polynomial.coeff_C_mul]
  have hpoly_comm : ∀ (p q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ k, p.coeff k ∈ Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
      (∀ k, q.coeff k ∈ Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
      p * q = q * p := by
    intro p q hp hq
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_bij (fun ij _ => ij.swap)
    · intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij ⊢
      show ij.2 + ij.1 = m
      omega
    · intro a₁ _ a₂ _ h
      apply Prod.ext
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h
    · intro b hb
      refine ⟨b.swap, ?_, Prod.swap_swap b⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb ⊢
      show b.2 + b.1 = m
      omega
    · intro ij _
      exact Subalgebra.mem_center_iff.mp (hq ij.2) (p.coeff ij.1)
  have hcoeff_mul_monomial_eq_zero :
      ∀ (q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (k : ℕ)
        (c : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (m : ℕ), m < k →
        (q * Polynomial.monomial k c).coeff m = 0 := by
    intro q k c m hm
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have h2 : ij.2 < k := by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      omega
    rw [Polynomial.coeff_monomial, Finsupp.single_apply,
      if_neg (show ¬ (k = ij.2) by omega), mul_zero]
  have hcoeff_monomial_mul_eq_zero :
      ∀ (q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (k : ℕ)
        (c : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (m : ℕ), m < k →
        (Polynomial.monomial k c * q).coeff m = 0 := by
    intro q k c m hm
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have h1 : ij.1 < k := by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      omega
    rw [Polynomial.coeff_monomial, Finsupp.single_apply,
      if_neg (show ¬ (k = ij.1) by omega), zero_mul]
  have hcross : ∀ (d₁ d₂ p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ k, d₂.coeff k ∈ Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
      (∀ m : ℤ, d₁.sum (fun k a => a * e.coeff (m + k)) =
        if m ≤ 0 then p.coeff (-m).toNat else 0) →
      ∀ n : ℤ, (d₁ * d₂).sum (fun m a => a * e.coeff (n + m)) =
        if n ≤ 0 then (d₂ * p).coeff (-n).toNat else 0 := by
    intro d₁ d₂ p e hd₂ hclear
    have hmono : ∀ (k : ℕ) (c : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        c ∈ Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) →
        ∀ n : ℤ, (d₁ * Polynomial.monomial k c).sum (fun m a => a * e.coeff (n + m)) =
          if n ≤ 0 then (Polynomial.monomial k c * p).coeff (-n).toNat else 0 := by
      intro k c hc n
      have hterm : ∀ i : ℕ,
          (d₁ * Polynomial.monomial k c).coeff (k + i) *
              e.coeff (n + ((k + i : ℕ) : ℤ)) =
            c * (d₁.coeff i * e.coeff ((n + (k : ℤ)) + (i : ℤ))) := by
        intro i
        have hci : (d₁ * Polynomial.monomial k c).coeff (k + i) = d₁.coeff i * c := by
          rw [add_comm k i]
          exact Polynomial.coeff_mul_monomial d₁ k i c
        have hidx : n + ((k + i : ℕ) : ℤ) = (n + (k : ℤ)) + (i : ℤ) := by
          push_cast
          ring
        rw [hci, hidx, ← mul_assoc,
          Subalgebra.mem_center_iff.mp hc (d₁.coeff i)]
      have hle : (d₁ * Polynomial.monomial k c).natDegree + 1 - k ≤
          d₁.natDegree + 1 := by
        have hle1 : (d₁ * Polynomial.monomial k c).natDegree ≤ d₁.natDegree + k := by
          calc (d₁ * Polynomial.monomial k c).natDegree ≤
                d₁.natDegree + (Polynomial.monomial k c).natDegree := by
                exact Polynomial.natDegree_mul_le
            _ ≤ d₁.natDegree + k := by
                have hmono_deg : (Polynomial.monomial k c).natDegree ≤ k :=
                  Polynomial.natDegree_monomial_le c
                omega
        omega
      have hIco : (∑ m ∈ Finset.Ico k ((d₁ * Polynomial.monomial k c).natDegree + 1),
            (d₁ * Polynomial.monomial k c).coeff m * e.coeff (n + (m : ℤ))) =
          ∑ m ∈ Finset.range ((d₁ * Polynomial.monomial k c).natDegree + 1),
            (d₁ * Polynomial.monomial k c).coeff m * e.coeff (n + (m : ℤ)) := by
        rw [Finset.range_eq_Ico]
        apply Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le k))
        intro m hm hmnot
        have hmk : m < k := by
          by_contra hge
          push_neg at hge
          exact hmnot (Finset.mem_Ico.mpr ⟨hge, (Finset.mem_Ico.mp hm).2⟩)
        rw [hcoeff_mul_monomial_eq_zero _ _ _ _ hmk, zero_mul]
      have hext : (∑ i ∈ Finset.range ((d₁ * Polynomial.monomial k c).natDegree + 1 - k),
            c * (d₁.coeff i * e.coeff ((n + (k : ℤ)) + (i : ℤ)))) =
          c * d₁.sum (fun i a => a * e.coeff ((n + (k : ℤ)) + i)) := by
        rw [Polynomial.sum_over_range _ (fun i => zero_mul _)]
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_subset (Finset.range_mono hle)
        intro i _ hi2
        have hge : (d₁ * Polynomial.monomial k c).natDegree + 1 - k ≤ i := by
          by_contra hlt
          have hlt2 : i < (d₁ * Polynomial.monomial k c).natDegree + 1 - k := by omega
          exact hi2 (Finset.mem_range.mpr hlt2)
        have hcoeff0 : d₁.coeff i * c = 0 := by
          have h0 : (d₁ * Polynomial.monomial k c).coeff (k + i) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [add_comm k i, Polynomial.coeff_mul_monomial] at h0
          exact h0
        calc c * (d₁.coeff i * e.coeff ((n + (k : ℤ)) + (i : ℤ)))
            = (d₁.coeff i * c) * e.coeff ((n + (k : ℤ)) + (i : ℤ)) := by
              rw [← mul_assoc, Subalgebra.mem_center_iff.mp hc (d₁.coeff i)]
          _ = 0 := by rw [hcoeff0, zero_mul]
      have hshift : (d₁ * Polynomial.monomial k c).sum (fun m a => a * e.coeff (n + m)) =
          c * (if n + (k : ℤ) ≤ 0 then p.coeff (-(n + (k : ℤ))).toNat else 0) := by
        rw [Polynomial.sum_over_range _ (fun m => zero_mul _), ← hIco,
          Finset.sum_Ico_eq_sum_range]
        simp only [hterm]
        rw [hext, hclear (n + (k : ℤ))]
      rw [hshift]
      by_cases hn : n ≤ 0
      · rw [if_pos hn]
        by_cases hk : k ≤ (-n).toNat
        · have hnk : n + (k : ℤ) ≤ 0 := by omega
          rw [if_pos hnk]
          have hj : (-n).toNat = ((-n).toNat - k) + k := (Nat.sub_add_cancel hk).symm
          rw [hj, Polynomial.coeff_monomial_mul]
          have hidx : (-n).toNat - k = (-(n + (k : ℤ))).toNat := by omega
          rw [hidx]
        · have hlt : (-n).toNat < k := by omega
          have hnk : ¬ n + (k : ℤ) ≤ 0 := by omega
          rw [if_neg hnk, mul_zero]
          exact (hcoeff_monomial_mul_eq_zero p k c _ hlt).symm
      · rw [if_neg hn]
        have hnk : ¬ n + (k : ℤ) ≤ 0 := by omega
        rw [if_neg hnk, mul_zero]
    have key : ∀ (s : Finset ℕ)
        (d₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
        d₂.support ⊆ s →
        (∀ k, d₂.coeff k ∈ Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
        ∀ n : ℤ, (d₁ * d₂).sum (fun m a => a * e.coeff (n + m)) =
          if n ≤ 0 then (d₂ * p).coeff (-n).toNat else 0 := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro d₂ hd₂ _ n
          have h0 : d₂ = 0 := by
            apply Polynomial.ext
            intro k
            simp only [Polynomial.coeff_zero]
            by_contra hne
            exact absurd (hd₂ (Polynomial.mem_support_iff.mpr hne))
              (Finset.notMem_empty k)
          rw [h0]
          simp [Polynomial.sum_def]
      | insert k s hk ih =>
          intro d₂ hd₂ hcent n
          have hcleq : d₂.coeff k ∈ Subalgebra.center ℂ
              (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := hcent k
          set d₂' := d₂ - Polynomial.monomial k (d₂.coeff k) with hd₂'def
          have hdecomp : d₂ = d₂' + Polynomial.monomial k (d₂.coeff k) := by
            rw [hd₂'def]
            exact (sub_add_cancel _ _).symm
          have hcoeff' : ∀ i, d₂'.coeff i = if i = k then 0 else d₂.coeff i := by
            intro i
            by_cases hik : i = k
            · subst hik
              simp [hd₂'def]
            · simp only [hd₂'def, Polynomial.coeff_sub, Polynomial.coeff_monomial,
                Finsupp.single_apply, if_neg hik,
                if_neg (show ¬ (k = i) from fun hkk => hik hkk.symm), sub_zero]
          have hsupp' : d₂'.support ⊆ s := by
            intro i hi
            rw [Polynomial.mem_support_iff, hcoeff'] at hi
            split_ifs at hi with hik
            · simp at hi
            · have hmem : i ∈ d₂.support := Polynomial.mem_support_iff.mpr hi
              have hmem2 := hd₂ hmem
              rw [Finset.mem_insert] at hmem2
              rcases hmem2 with h | h
              · exact absurd h hik
              · exact h
          have hcent' : ∀ i, d₂'.coeff i ∈ Subalgebra.center ℂ
              (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
            intro i
            rw [hcoeff']
            split_ifs with hik
            · exact Subalgebra.zero_mem _
            · exact hcent i
          have ih_n := ih d₂' hsupp' hcent' n
          have hmono_n := hmono k (d₂.coeff k) hcleq n
          rw [hdecomp, mul_add,
            Polynomial.sum_add_index _ _ _ (fun i => zero_mul _)
              (fun i a b => add_mul a b _), ih_n, hmono_n, add_mul]
          by_cases hn : n ≤ 0 <;> simp [hn, Polynomial.coeff_add]
    exact key d₂.support d₂ (Finset.Subset.refl _) hd₂
  have hadd : ∀ (y₁ y₂ : LocalizedBorelLoopCohomology F ℂ)
      (s₁ s₂ : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F y₁ s₁ → CenterInverseLambdaExpansion F y₂ s₂ →
        CenterInverseLambdaExpansion F (y₁ + y₂) (s₁ + s₂) := by
    intro y₁ y₂ s₁ s₂ h1 h2
    obtain ⟨t₁, p₁, hlead1, hunit1, hval1, hcoeff1⟩ :=
      (centerInverseLambdaExpansion_iff F y₁ s₁).mp h1
    obtain ⟨t₂, p₂, hlead2, hunit2, hval2, hcoeff2⟩ :=
      (centerInverseLambdaExpansion_iff F y₂ s₂).mp h2
    have hunit1' : IsUnit ((t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) := hunit1
    have hval1' : (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * y₁ =
        p₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := hval1
    have hcoeff1' : ∀ n : ℤ, (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
          (fun k d => d * s₁.coeff (n + k)) =
        if n ≤ 0 then p₁.coeff (-n).toNat else 0 := hcoeff1
    have hunit2' : IsUnit ((t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) := hunit2
    have hval2' : (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * y₂ =
        p₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := hval2
    have hcoeff2' : ∀ n : ℤ, (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
          (fun k d => d * s₂.coeff (n + k)) =
        if n ≤ 0 then p₂.coeff (-n).toNat else 0 := hcoeff2
    have hcent1 : ∀ k, (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k ∈
        Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
      intro k
      rw [Polynomial.coeff_map]
      exact (t₁.coeff k).2
    have hcent2 : ∀ k, (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k ∈
        Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
      intro k
      rw [Polynomial.coeff_map]
      exact (t₂.coeff k).2
    have hdeneq : (t₁ * t₂).map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom =
        (t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
        (t₂.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) :=
      Polynomial.map_mul _
    have hlead : IsUnit (t₁ * t₂).leadingCoeff := by
      by_cases hsub : Subsingleton (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      · haveI := hsub
        rw [Subsingleton.elim (t₁ * t₂).leadingCoeff 1]
        exact isUnit_one
      · haveI : Nontrivial (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
          not_subsingleton_iff_nontrivial.mp hsub
        rw [Polynomial.leadingCoeff_mul' (IsUnit.ne_zero (IsUnit.mul hlead1 hlead2))]
        exact IsUnit.mul hlead1 hlead2
    refine (centerInverseLambdaExpansion_iff F (y₁ + y₂) (s₁ + s₂)).mpr
      ⟨t₁ * t₂, (t₂.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₁ +
        (t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₂,
        hlead, ?_, ?_, ?_⟩
    · rw [hdeneq, hval_mul]
      exact IsUnit.mul hunit1' hunit2'
    · have hcomm : (t₁.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          (t₂.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
          (t₂.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          (t₁.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
        rw [← hval_mul, ← hval_mul, hpoly_comm _ _ hcent1 hcent2]
      calc ((t₁ * t₂).map (Subalgebra.center ℂ
              (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
              (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * (y₁ + y₂)
          = (((t₁.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
                (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) *
              ((t₂.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
                (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F))) * (y₁ + y₂) := by
            rw [hdeneq, hval_mul]
        _ = (t₂.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
                (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
              ((t₁.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
                (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * y₁) +
            (t₁.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
                (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
              ((t₂.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
                (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * y₂) := by
            rw [mul_add]
            nth_rewrite 1 [hcomm]
            rw [← mul_assoc, ← mul_assoc]
        _ = (((t₂.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₁ +
              (t₁.map (Subalgebra.center ℂ
                (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₂).eval₂
              (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) := by
            rw [Polynomial.eval₂_add, hval_mul, hval_mul, hval1', hval2']
    · intro n
      have hsplit : ((t₁ * t₂).map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
            (fun k a => a * (s₁ + s₂).coeff (n + k)) =
          ((t₁ * t₂).map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
            (fun k a => a * s₁.coeff (n + k)) +
          ((t₁ * t₂).map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
            (fun k a => a * s₂.coeff (n + k)) := by
        rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [HahnSeries.coeff_add, mul_add]
      have hc1 := hcross (t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)
        (t₂.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)
        p₁ s₁ hcent2 hcoeff1' n
      have hc2 := hcross (t₂.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)
        (t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)
        p₂ s₂ hcent1 hcoeff2' n
      rw [hsplit, hdeneq, hc1,
        hpoly_comm (t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)
          (t₂.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)
          hcent1 hcent2, hc2]
      by_cases hn : n ≤ 0 <;> simp [hn, Polynomial.coeff_add]
  have hfin : ∀ {ι : Type} (t : Finset ι) (X : ι → LocalizedBorelLoopCohomology F ℂ)
      (E : ι → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ i ∈ t, CenterInverseLambdaExpansion F (X i) (E i)) →
        CenterInverseLambdaExpansion F (∑ i ∈ t, X i) (∑ i ∈ t, E i) := by
    intro ι t
    classical
    induction t using Finset.induction with
    | empty =>
        intro X E _
        simpa using hzero
    | insert a t ha ih =>
        intro X E hh
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact hadd _ _ _ _ (hh a (Finset.mem_insert_self a t))
          (ih X E fun i hi => hh i (Finset.mem_insert_of_mem hi))
  have hinner : ∀ (i : Fin N) (p : Polynomial ℂ),
      CenterInverseLambdaExpansion F (p.sum fun n a => a • x i n)
        (p.sum fun n a => a • e i n) := by
    intro i p
    rw [Polynomial.sum_def, Polynomial.sum_def]
    apply hfin p.support (fun n : ℕ => p.coeff n • x i n) (fun n : ℕ => p.coeff n • e i n)
    intro n _
    exact hsmul _ _ _ (h i n)
  show CenterInverseLambdaExpansion F (∑ i ∈ c.support, (c i).sum fun n a => a • x i n)
    (∑ i ∈ c.support, (c i).sum fun n a => a • e i n)
  apply hfin c.support
  intro i _
  exact hinner i (c i)

end HodgeAtoms
