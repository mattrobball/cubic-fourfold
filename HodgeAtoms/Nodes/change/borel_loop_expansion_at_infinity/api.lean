module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import all HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import TauCeti.Algebra.BigOperators.Finset.Range

@[expose] public noncomputable section

open scoped TensorProduct
namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (R : Type) [CommRing R]



/-- An unlocalized polynomial has its ordinary, finitely supported expansion. -/
@[blueprint "borel_polynomial_expansion_at_infinity"]
theorem borelPolynomialExpansionAtInfinity (p : BorelLoopCohomologyRing Y R) :
    BorelLoopExpansionAtInfinity Y R
      ((1 : HomogeneousParameterLocalization R) ⊗ₜ[MvPolynomial Bool R] p)
      (fun i => if 0 ≤ i then p.coeff i.toNat else 0) := by
  refine ⟨⟨p.natDegree, ?_⟩, 1, p, ?_, ?_, ?_⟩
  · intro i hi
    have h : (p.natDegree : ℤ) < i := hi
    change (if 0 ≤ i then p.coeff i.toNat else 0) = 0
    rw [ite_eq_left (by omega : 0 ≤ i)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro b _ hb i
    have h := hb i
    change ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) 1).sum _ = 0 at h
    rw [map_one, ← Polynomial.C_1, Polynomial.sum_C_index (by simp)] at h
    simpa using h
  · simp [Localization.mk_one_eq_algebraMap]
  · intro i
    change ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) 1).sum _ = _
    rw [map_one, ← Polynomial.C_1, Polynomial.sum_C_index (by simp)]
    simp

/-- Unfold `BorelLoopExpansionAtInfinity` into its upper-boundedness, injective homogeneous
denominator, localized presentation, and coefficientwise convolution identity. -/
theorem borelLoopExpansionAtInfinity_iff
    (v : LocalizedBorelLoopCohomology Y R)
    (a : ℤ → BorelCohomologyRing Y R) :
    let denominators :=
      Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    BorelLoopExpansionAtInfinity Y R v a ↔
      (∃ N : ℤ, ∀ i > N, a i = 0) ∧
        ∃ (s : denominators) (p : BorelLoopCohomologyRing Y R),
          (∀ (b : ℤ → BorelCohomologyRing Y R), (∃ N : ℤ, ∀ i > N, b i = 0) →
            (∀ i : ℤ,
              ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
                (fun j c => c * b (i - j)) = 0) →
            ∀ i : ℤ, b i = 0) ∧
          v = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p ∧
          ∀ i : ℤ,
            ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
              (fun j c => c * a (i - j)) = if 0 ≤ i then p.coeff i.toNat else 0 := by
  rfl

/-- Integer multiples of a localized Borel loop have the termwise integer
multiple of its expansion at infinity. -/
theorem borelLoopExpansionAtInfinity_zsmul (n : ℤ)
    {v : LocalizedBorelLoopCohomology Y R} {a : ℤ → BorelCohomologyRing Y R}
    (h : BorelLoopExpansionAtInfinity Y R v a) :
    BorelLoopExpansionAtInfinity Y R (n • v) (fun i => n • a i) := by
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ := h
  refine ⟨⟨N, fun i hi => by simp [hN i hi]⟩, s, n • p, hinj, ?_, ?_⟩
  · rw [hv]
    exact (map_zsmul (TensorProduct.mk (MvPolynomial Bool R)
      (HomogeneousParameterLocalization R) (BorelLoopCohomologyRing Y R)
      (Localization.mk 1 s)) n p).symm
  · intro i
    have hsum : ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * (n • a (i - j))) =
        n • ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * a (i - j)) := by
      unfold Polynomial.sum
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      show (((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).coeff j) *
            (n • a (i - (j : ℤ))) =
          n • ((((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).coeff j) *
            a (i - (j : ℤ)))
      rw [zsmul_eq_mul', zsmul_eq_mul', mul_assoc]
    rw [hsum, hconv i]
    by_cases hi : 0 ≤ i <;> simp [hi]

/-- Multiplication by the loop parameter `z` shifts the expansion at infinity
up by one exponent. -/
theorem borelLoopExpansionAtInfinity_z_mul
    {v : LocalizedBorelLoopCohomology Y R} {a : ℤ → BorelCohomologyRing Y R}
    (h : BorelLoopExpansionAtInfinity Y R v a) :
    BorelLoopExpansionAtInfinity Y R
      ((algebraMap (MvPolynomial Bool R) (LocalizedBorelLoopCohomology Y R)
        (MvPolynomial.X false)) * v) (fun i => a (i - 1)) := by
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ := h
  refine ⟨⟨N + 1, fun i hi => hN (i - 1) (by omega)⟩, s, Polynomial.X * p, hinj, ?_, ?_⟩
  · rw [hv, ← Algebra.smul_def, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
      Algebra.smul_def, borelLoopAlgebra_algebraMap_X_false]
  · intro i
    have hshift : ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * a ((i - j) - 1)) =
        ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * a ((i - 1) - j)) := by
      congr 1
      funext j c
      rw [show (i - (j : ℤ)) - 1 = (i - 1) - (j : ℤ) by ring]
    rw [hshift, hconv (i - 1)]
    by_cases hi0 : 0 ≤ i
    · by_cases hi1 : 0 ≤ i - 1
      · rw [ite_eq_left hi1, ite_eq_left hi0]
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) :=
          ⟨i.toNat, (Int.toNat_of_nonneg hi0).symm⟩
        cases n with
        | zero => omega
        | succ n => simp [Polynomial.coeff_X_mul]
      · have hi00 : i = 0 := by omega
        subst hi00
        simp
    · rw [ite_eq_right hi0, ite_eq_right (by omega : ¬ 0 ≤ i - 1)]

/-- Convolution with a polynomial coefficient sequence, written as a finite
range sum over its degrees. -/
theorem borelLoopExpansionAtInfinity_sum_range (u : BorelLoopCohomologyRing Y R)
        (x : ℤ → BorelCohomologyRing Y R) (i : ℤ) :
      u.sum (fun j c => c * x (i - (j : ℤ))) =
        ∑ j ∈ Finset.range (u.natDegree + 1), u.coeff j * x (i - (j : ℤ)) := by
    have h0 : ∀ n : ℕ, (fun j c => c * x (i - (j : ℤ))) n 0 = 0 := fun n => by simp
    rw [Polynomial.sum_over_range _ h0]
/-- Convolution with a polynomial is additive in the coefficient sequence. -/
theorem borelLoopExpansionAtInfinity_conv_add (u : BorelLoopCohomologyRing Y R)
        (x y : ℤ → BorelCohomologyRing Y R) (i : ℤ) :
      u.sum (fun j c => c * (x (i - (j : ℤ)) + y (i - (j : ℤ)))) =
        u.sum (fun j c => c * x (i - (j : ℤ))) +
          u.sum (fun j c => c * y (i - (j : ℤ))) := by
    have hL : u.sum (fun j c => c * (x (i - (j : ℤ)) + y (i - (j : ℤ)))) =
        ∑ j ∈ Finset.range (u.natDegree + 1), u.coeff j * (x (i - (j : ℤ)) + y (i - (j : ℤ))) := by
      have h0 : ∀ n : ℕ, (fun j c => c * (x (i - (j : ℤ)) + y (i - (j : ℤ)))) n 0 = 0 :=
        fun n => by simp
      rw [Polynomial.sum_over_range _ h0]
    rw [hL, borelLoopExpansionAtInfinity_sum_range Y R u x i, borelLoopExpansionAtInfinity_sum_range Y R u y i, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add]
/-- The coefficients of a polynomial product are the convolution of the left
factor with the coefficient sequence of the right factor. -/
theorem borelLoopExpansionAtInfinity_coeff_conv (u q : BorelLoopCohomologyRing Y R) (n : ℕ) :
      (u * q).coeff n = u.sum (fun j c => c *
        (fun i => if 0 ≤ i then q.coeff i.toNat else 0) ((n : ℤ) - (j : ℤ))) := by
    have hcoeff : (u * q).coeff n =
        ∑ j ∈ Finset.range (n + 1), u.coeff j * q.coeff (n - j) := by
      rw [Polynomial.coeff_mul]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => u.coeff j * q.coeff k) n
    rw [hcoeff, borelLoopExpansionAtInfinity_sum_range Y R u (fun i => if 0 ≤ i then q.coeff i.toNat else 0) (n : ℤ)]
    have hterm : ∀ j : ℕ, u.coeff j *
          (fun i => if 0 ≤ i then q.coeff i.toNat else 0) ((n : ℤ) - (j : ℤ)) =
        if j ≤ n then u.coeff j * q.coeff (n - j) else 0 := by
      intro j
      by_cases hj : j ≤ n
      · rw [ite_eq_left hj]
        have hcast : ((n : ℤ) - (j : ℤ)) = ((n - j : ℕ) : ℤ) := by
          rw [Nat.cast_sub hj]
        show u.coeff j * (if 0 ≤ (n : ℤ) - (j : ℤ) then q.coeff (((n : ℤ) - (j : ℤ)).toNat)
          else 0) = u.coeff j * q.coeff (n - j)
        rw [ite_eq_left (by omega : (0 : ℤ) ≤ (n : ℤ) - (j : ℤ)), hcast, Int.toNat_natCast]
      · rw [ite_eq_right hj]
        show u.coeff j * (if 0 ≤ (n : ℤ) - (j : ℤ) then q.coeff (((n : ℤ) - (j : ℤ)).toNat)
          else 0) = 0
        rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ (n : ℤ) - (j : ℤ)), mul_zero]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    calc ∑ j ∈ Finset.range (n + 1), u.coeff j * q.coeff (n - j)
        = ∑ j ∈ Finset.range (n + 1),
            (if j ≤ n then u.coeff j * q.coeff (n - j) else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [ite_eq_left (by have h1 := Finset.mem_range.mp hj; omega)]
      _ = ∑ j ∈ Finset.range (n + 1) ∪ Finset.range (u.natDegree + 1),
            (if j ≤ n then u.coeff j * q.coeff (n - j) else 0) := by
          apply Finset.sum_subset Finset.subset_union_left
          intro j _ hjA
          rw [ite_eq_right (by simp only [Finset.mem_range, not_lt] at hjA; omega)]
      _ = ∑ j ∈ Finset.range (u.natDegree + 1),
            (if j ≤ n then u.coeff j * q.coeff (n - j) else 0) := by
          apply Eq.symm
          apply Finset.sum_subset Finset.subset_union_right
          intro j _ hjB
          have hcoeff0 : u.coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by
              simp only [Finset.mem_range, not_lt] at hjB; omega)
          by_cases hj : j ≤ n <;> simp [hj, hcoeff0]
/-- Coefficients of a scalar polynomial in `R[λ, z]` are central in Borel
cohomology. -/
theorem borelLoopExpansionAtInfinity_coeff_comm (r : MvPolynomial Bool R) (j : ℕ) (h : BorelCohomologyRing Y R) :
      ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) r).coeff j * h =
        h * ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) r).coeff j := by
    have hc := Algebra.commutes r (Polynomial.C h)
    have h2 := congrArg (fun q : BorelLoopCohomologyRing Y R => q.coeff j) hc
    simpa [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul] using h2
/-- Convolution with a polynomial preserves vanishing above some exponent. -/
theorem borelLoopExpansionAtInfinity_conv_bounded (u : BorelLoopCohomologyRing Y R)
        (x : ℤ → BorelCohomologyRing Y R) (hx : (∃ N : ℤ, ∀ i > N, x i = 0)) :
        ∃ N : ℤ, ∀ i > N, u.sum (fun j c => c * x (i - (j : ℤ))) = 0 := by
    obtain ⟨N, hN⟩ := hx
    refine ⟨N + (u.natDegree : ℤ), fun i hi => ?_⟩
    rw [borelLoopExpansionAtInfinity_sum_range]
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : (j : ℤ) ≤ (u.natDegree : ℤ) := by
      have h1 := Finset.mem_range.mp hj; omega
    rw [hN (i - (j : ℤ)) (by omega), mul_zero]
/-- Convolution by scalar polynomials is associative. -/
theorem borelLoopExpansionAtInfinity_conv_assoc (s t : ↥(Submonoid.closure
          {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
        (x : ℤ → BorelCohomologyRing Y R) (i : ℤ) :
      ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) (s.val * t.val)).sum
          (fun j c => c * x (i - (j : ℤ))) =
        ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val).sum
          (fun j c => c * (((algebraMap (MvPolynomial Bool R)
            (BorelLoopCohomologyRing Y R)) s.val).sum
            (fun k d => d * x ((i - (j : ℤ)) - (k : ℤ))))) := by
    rw [map_mul]
    set SP := (algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val with hSP
    set TP := (algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val with hTP
    have hexpand : ∀ n : ℕ, (SP * TP).coeff n =
        ∑ j ∈ Finset.range (n + 1), SP.coeff j * TP.coeff (n - j) := by
      intro n
      rw [Polynomial.coeff_mul]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => SP.coeff j * TP.coeff k) n
    calc (SP * TP).sum (fun j c => c * x (i - (j : ℤ)))
        = ∑ n ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
            (SP * TP).coeff n * x (i - (n : ℤ)) := by
          rw [borelLoopExpansionAtInfinity_sum_range]
          apply Finset.sum_subset
            (Finset.range_mono (by
              have h1 : (SP * TP).natDegree ≤ SP.natDegree + TP.natDegree :=
                Polynomial.natDegree_mul_le; omega))
          intro n _ hn
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
            simp only [Finset.mem_range, not_lt] at hn; omega), zero_mul]
      _ = ∑ n ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
            ∑ j ∈ Finset.range (n + 1), (SP.coeff j * TP.coeff (n - j)) * x (i - (n : ℤ)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [hexpand, Finset.sum_mul]
      _ = ∑ k ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
            ∑ j ∈ Finset.range (SP.natDegree + TP.natDegree - k + 1),
              (SP.coeff k * TP.coeff j) * x (i - ((k + j : ℕ) : ℤ)) := by
          rw [Finset.sum_range_succ_sum_range_succ_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.add_sub_cancel_left]
      _ = ∑ k ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
            ∑ j ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
              (SP.coeff k * TP.coeff j) * x (i - ((k + j : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_subset
            (Finset.range_mono (by omega : SP.natDegree + TP.natDegree - k + 1 ≤
              SP.natDegree + TP.natDegree + 1))
          intro j _ hj
          have hjM : SP.natDegree + TP.natDegree < k + j := by
            simp only [Finset.mem_range, not_lt] at hj; omega
          by_cases hkSP : SP.natDegree < k
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hkSP]
          · have hTPj : TP.natDegree < j := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hTPj]
      _ = ∑ j ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
            ∑ k ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
              (SP.coeff k * TP.coeff j) * x (i - ((k + j : ℕ) : ℤ)) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range (TP.natDegree + 1),
            ∑ k ∈ Finset.range (SP.natDegree + 1),
              (SP.coeff k * TP.coeff j) * x (i - ((k + j : ℕ) : ℤ)) := by
          apply Eq.symm
          trans ∑ j ∈ Finset.range (TP.natDegree + 1),
              ∑ k ∈ Finset.range (SP.natDegree + TP.natDegree + 1),
                (SP.coeff k * TP.coeff j) * x (i - ((k + j : ℕ) : ℤ))
          · apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_subset
              (Finset.range_mono (by omega : SP.natDegree + 1 ≤
                SP.natDegree + TP.natDegree + 1))
            intro k _ hk
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show SP.natDegree < k by
              simp only [Finset.mem_range, not_lt] at hk; omega)]
          · apply Finset.sum_subset
              (Finset.range_mono (by omega : TP.natDegree + 1 ≤
                SP.natDegree + TP.natDegree + 1))
            intro j _ hjB
            apply Finset.sum_eq_zero
            intro k _
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show TP.natDegree < j by
              simp only [Finset.mem_range, not_lt] at hjB; omega)]
      _ = TP.sum (fun j c => c * (SP.sum (fun k d => d * x ((i - (j : ℤ)) - (k : ℤ))))) := by
          rw [borelLoopExpansionAtInfinity_sum_range Y R TP (fun k => SP.sum (fun l d => d * x (k - (l : ℤ)))) i]
          apply Finset.sum_congr rfl
          intro j _
          show (∑ k ∈ Finset.range (SP.natDegree + 1),
              (SP.coeff k * TP.coeff j) * x (i - ((k + j : ℕ) : ℤ))) =
            TP.coeff j * (SP.sum (fun l d => d * x ((i - (j : ℤ)) - (l : ℤ))))
          rw [borelLoopExpansionAtInfinity_sum_range, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          have hidx : i - ((k + j : ℕ) : ℤ) = (i - (j : ℤ)) - (k : ℤ) := by
            push_cast; ring
          rw [hidx, show SP.coeff k * TP.coeff j = TP.coeff j * SP.coeff k from
            borelLoopExpansionAtInfinity_coeff_comm Y R s.val k (TP.coeff j), mul_assoc]

/-- Expansions at infinity are additive: the sum of two expansions, with the
product denominator and cross-multiplied numerators, represents the sum of
the loops. -/
theorem borelLoopExpansionAtInfinity_add
    {v w : LocalizedBorelLoopCohomology Y R} {a b : ℤ → BorelCohomologyRing Y R}
    (hv : BorelLoopExpansionAtInfinity Y R v a)
    (hw : BorelLoopExpansionAtInfinity Y R w b) :
    BorelLoopExpansionAtInfinity Y R (v + w) (fun i => a i + b i) := by
  obtain ⟨⟨Na, hNa⟩, s, p, hs_inj, hv_eq, hs_conv⟩ := hv
  obtain ⟨⟨Nb, hNb⟩, t, q, ht_inj, hw_eq, ht_conv⟩ := hw
  have hseq_t : (fun k => ((algebraMap (MvPolynomial Bool R)
          (BorelLoopCohomologyRing Y R)) t.val).sum
        (fun j c => c * b (k - (j : ℤ)))) =
      fun k => if 0 ≤ k then q.coeff k.toNat else 0 :=
    funext ht_conv
  have hinj_mul : ∀ (b' : ℤ → BorelCohomologyRing Y R),
      (∃ N : ℤ, ∀ i > N, b' i = 0) →
      (∀ i : ℤ, ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R))
        (s.val * t.val)).sum (fun j c => c * b' (i - (j : ℤ))) = 0) →
      ∀ i : ℤ, b' i = 0 := by
    intro b' hb' hzero
    refine hs_inj b' hb' (fun k => ?_)
    exact ht_inj _ (borelLoopExpansionAtInfinity_conv_bounded Y R _ _ hb')
      (fun k => (borelLoopExpansionAtInfinity_conv_assoc Y R s t b' k).symm.trans (hzero k)) k
  have hmk_self_t : (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R))
        t.val * Localization.mk 1 t = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self t
  have hmk_self_s : (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R))
        s.val * Localization.mk 1 s = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self s
  have hmk_mul : Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})) =
      Localization.mk 1 s * Localization.mk 1 t := by
    have hmul := Localization.mk_mul (1 : MvPolynomial Bool R) 1 s t
    rw [hmul, one_mul]
    exact congrArg (Localization.mk 1) (Subtype.ext rfl)
  have hkey1 : (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] (t.val • p) =
      (Localization.mk 1 s) ⊗ₜ[MvPolynomial Bool R] p := by
    have hsmul : (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
          ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
          ⊗ₜ[MvPolynomial Bool R] (t.val • p) =
        t.val • ((Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
          ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
          ⊗ₜ[MvPolynomial Bool R] p) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    rw [hsmul, TensorProduct.smul_tmul', Algebra.smul_def, hmk_mul, ← mul_assoc,
      mul_comm ((algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R)) t.val)
        (Localization.mk 1 s), mul_assoc, hmk_self_t, mul_one]
  have hkey2 : (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] (s.val • q) =
      (Localization.mk 1 t) ⊗ₜ[MvPolynomial Bool R] q := by
    have hsmul : (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
          ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
          ⊗ₜ[MvPolynomial Bool R] (s.val • q) =
        s.val • ((Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
          ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
          ⊗ₜ[MvPolynomial Bool R] q) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    rw [hsmul, TensorProduct.smul_tmul', Algebra.smul_def, hmk_mul, ← mul_assoc,
      hmk_self_s, one_mul]
  refine ⟨⟨max Na Nb, fun i hi => by
      have h1 : i > Na := lt_of_le_of_lt (le_max_left _ _) hi
      have h2 : i > Nb := lt_of_le_of_lt (le_max_right _ _) hi
      simp [hNa i h1, hNb i h2]⟩,
    ⟨s.val * t.val, mul_mem s.2 t.2⟩, t.val • p + s.val • q, hinj_mul, ?_, ?_⟩
  · rw [hv_eq, hw_eq, ← hkey1, ← hkey2, TensorProduct.tmul_add]
  · intro i
    show ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) (s.val * t.val)).sum
        (fun j c => c * (fun i => a i + b i) (i - (j : ℤ))) =
      if 0 ≤ i then (t.val • p + s.val • q).coeff i.toNat else 0
    have hconvst_b : ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R))
          (s.val * t.val)).sum (fun j c => c * b (i - (j : ℤ))) =
        ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * ((fun k => if 0 ≤ k then q.coeff k.toNat else 0) (i - (j : ℤ)))) := by
      calc ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R))
              (s.val * t.val)).sum (fun j c => c * b (i - (j : ℤ)))
          = ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
              (fun j c => c * ((fun k => ((algebraMap (MvPolynomial Bool R)
                  (BorelLoopCohomologyRing Y R)) t.val).sum
                  (fun l d => d * b (k - (l : ℤ)))) (i - (j : ℤ)))) := by
            rw [show s.val * t.val = t.val * s.val from mul_comm _ _,
              borelLoopExpansionAtInfinity_conv_assoc Y R t s b i]
        _ = ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
              (fun j c => c * ((fun k => if 0 ≤ k then q.coeff k.toNat else 0)
                (i - (j : ℤ)))) := by
            rw [hseq_t]
    have hfirst : ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val).sum
          (fun j c => c * ((fun k => if 0 ≤ k then p.coeff k.toNat else 0) (i - (j : ℤ)))) =
        if 0 ≤ i then (t.val • p).coeff i.toNat else 0 := by
      by_cases hi : 0 ≤ i
      · rw [ite_eq_left hi, Algebra.smul_def, borelLoopExpansionAtInfinity_coeff_conv,
          Int.toNat_of_nonneg hi]
      · rw [ite_eq_right hi,
          borelLoopExpansionAtInfinity_sum_range Y R
            ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val)
            (fun k => if 0 ≤ k then p.coeff k.toNat else 0) i]
        apply Finset.sum_eq_zero
        intro j _
        show ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val).coeff j *
            (if 0 ≤ i - (j : ℤ) then p.coeff (i - (j : ℤ)).toNat else 0) = 0
        rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ i - (j : ℤ)), mul_zero]
    have hsecond : ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R))
          (s.val * t.val)).sum (fun j c => c * b (i - (j : ℤ))) =
        if 0 ≤ i then (s.val • q).coeff i.toNat else 0 := by
      rw [hconvst_b]
      by_cases hi : 0 ≤ i
      · rw [ite_eq_left hi, Algebra.smul_def, borelLoopExpansionAtInfinity_coeff_conv,
          Int.toNat_of_nonneg hi]
      · rw [ite_eq_right hi,
          borelLoopExpansionAtInfinity_sum_range Y R
            ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val)
            (fun k => if 0 ≤ k then q.coeff k.toNat else 0) i]
        apply Finset.sum_eq_zero
        intro j _
        show ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).coeff j *
            (if 0 ≤ i - (j : ℤ) then q.coeff (i - (j : ℤ)).toNat else 0) = 0
        rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ i - (j : ℤ)), mul_zero]
    calc ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R))
            (s.val * t.val)).sum (fun j c => c * (fun i => a i + b i) (i - (j : ℤ)))
        = ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val).sum
            (fun j c => c * ((fun k => (if 0 ≤ k then p.coeff k.toNat else 0) +
                ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
                  (fun l d => d * b (k - (l : ℤ)))) (i - (j : ℤ)))) := by
          rw [borelLoopExpansionAtInfinity_conv_assoc Y R s t (fun i => a i + b i) i]
          congr 1
          funext j c
          congr 1
          show ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
                (fun l d => d * (a ((i - (j : ℤ)) - (l : ℤ)) + b ((i - (j : ℤ)) - (l : ℤ)))) =
              (if 0 ≤ i - (j : ℤ) then p.coeff (i - (j : ℤ)).toNat else 0) +
                ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
                  (fun l d => d * b ((i - (j : ℤ)) - (l : ℤ)))
          rw [borelLoopExpansionAtInfinity_conv_add, hs_conv]
      _ = ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val).sum
            (fun j c => c * ((fun k => if 0 ≤ k then p.coeff k.toNat else 0) (i - (j : ℤ)))) +
          ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R))
            (s.val * t.val)).sum (fun j c => c * b (i - (j : ℤ))) := by
          show ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val).sum
              (fun j c => c * (((fun k => if 0 ≤ k then p.coeff k.toNat else 0) (i - (j : ℤ))) +
                ((fun k => ((algebraMap (MvPolynomial Bool R)
                  (BorelLoopCohomologyRing Y R)) s.val).sum
                  (fun l d => d * b (k - (l : ℤ)))) (i - (j : ℤ))))) = _
          refine Eq.trans (borelLoopExpansionAtInfinity_conv_add Y R
            ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val)
            (fun k => if 0 ≤ k then p.coeff k.toNat else 0)
            (fun k => ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
              (fun l d => d * b (k - (l : ℤ)))) i) ?_
          congr 1
          exact (borelLoopExpansionAtInfinity_conv_assoc Y R s t b i).symm
      _ = (if 0 ≤ i then (t.val • p).coeff i.toNat else 0) +
            (if 0 ≤ i then (s.val • q).coeff i.toNat else 0) := by
          rw [hfirst, hsecond]
      _ = if 0 ≤ i then (t.val • p + s.val • q).coeff i.toNat else 0 := by
          by_cases hi : 0 ≤ i
          · simp [hi]
          · simp [hi]

/-- The zero loop has the zero expansion at infinity. -/
theorem borelLoopExpansionAtInfinity_zero :
    BorelLoopExpansionAtInfinity Y R 0 (fun _ => 0) := by
  refine ⟨⟨0, fun i _ => rfl⟩, 1, 0, ?_, by simp, ?_⟩
  · intro b _ hb i
    have h := hb i
    change ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) 1).sum _ = 0 at h
    rw [map_one, ← Polynomial.C_1, Polynomial.sum_C_index (by simp)] at h
    simpa using h
  · intro i
    change ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) 1).sum _ = _
    rw [map_one, ← Polynomial.C_1, Polynomial.sum_C_index (by simp)]
    split_ifs <;> simp

/-- Scalar multiples of a localized Borel loop have the termwise scalar
multiple of its expansion at infinity, for scalars in the coefficient ring. -/
theorem borelLoopExpansionAtInfinity_smul (c : R)
    {v : LocalizedBorelLoopCohomology Y R} {a : ℤ → BorelCohomologyRing Y R}
    (h : BorelLoopExpansionAtInfinity Y R v a) :
    BorelLoopExpansionAtInfinity Y R (c • v) (fun i => c • a i) := by
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ := h
  refine ⟨⟨N, fun i hi => by simp [hN i hi]⟩, s, c • p, hinj, ?_, ?_⟩
  · rw [hv]
    have h1loc : ∀ y : LocalizedBorelLoopCohomology Y R,
        c • y = (algebraMap R (MvPolynomial Bool R) c) • y :=
      fun y => (IsScalarTower.algebraMap_smul (R := R) (A := MvPolynomial Bool R) c y).symm
    have h1loop : ∀ q : BorelLoopCohomologyRing Y R,
        c • q = (algebraMap R (MvPolynomial Bool R) c) • q :=
      fun q => (IsScalarTower.algebraMap_smul (R := R) (A := MvPolynomial Bool R) c q).symm
    rw [h1loc, TensorProduct.smul_tmul', TensorProduct.smul_tmul, ← h1loop]
  · intro i
    have hsum : ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c' => c' * (c • a (i - j))) =
        c • ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c' => c' * a (i - j)) := by
      unfold Polynomial.sum
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      show (((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).coeff j) *
            (c • a (i - (j : ℤ))) =
          c • ((((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).coeff j) *
            a (i - (j : ℤ)))
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
        borelLoopExpansionAtInfinity_coeff_comm Y R s.val j
          ((algebraMap R (BorelCohomologyRing Y R)) c), mul_assoc]
    rw [hsum, hconv i]
    by_cases hi : 0 ≤ i <;> simp [hi]

/-- Powers of the loop parameter `z` shift the expansion at infinity by the
power. -/
theorem borelLoopExpansionAtInfinity_z_pow_mul (n : ℕ)
    {v : LocalizedBorelLoopCohomology Y R} {a : ℤ → BorelCohomologyRing Y R}
    (h : BorelLoopExpansionAtInfinity Y R v a) :
    BorelLoopExpansionAtInfinity Y R
      ((algebraMap (MvPolynomial Bool R) (LocalizedBorelLoopCohomology Y R)
        (MvPolynomial.X false)) ^ n * v) (fun i => a (i - (n : ℤ))) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hseq : (fun i => a (i - 1 - (n : ℤ))) = (fun i => a (i - ((n + 1 : ℕ) : ℤ))) := by
      funext i
      congr 1
      push_cast
      ring
    have hz : BorelLoopExpansionAtInfinity Y R
        ((algebraMap (MvPolynomial Bool R) (LocalizedBorelLoopCohomology Y R)
          (MvPolynomial.X false)) *
          ((algebraMap (MvPolynomial Bool R) (LocalizedBorelLoopCohomology Y R)
            (MvPolynomial.X false)) ^ n * v)) (fun i => a (i - 1 - (n : ℤ))) :=
      borelLoopExpansionAtInfinity_z_mul Y R ih
    rw [hseq] at hz
    rwa [pow_succ', mul_assoc]

/-- Finite sums of expansions at infinity represent the sum of the loops,
with the pointwise sum of the coefficient sequences. -/
theorem borelLoopExpansionAtInfinity_sum {ι : Type*} (s : Finset ι)
    (f : ι → LocalizedBorelLoopCohomology Y R) (a : ι → ℤ → BorelCohomologyRing Y R)
    (h : ∀ i ∈ s, BorelLoopExpansionAtInfinity Y R (f i) (a i)) :
    BorelLoopExpansionAtInfinity Y R (∑ i ∈ s, f i) (fun k => ∑ i ∈ s, a i k) := by
  classical
  revert h
  induction s using Finset.induction with
  | empty =>
    intro _
    simpa using borelLoopExpansionAtInfinity_zero Y R
  | insert i0 s hi0 ih =>
    intro h
    have hseq : (fun k => ∑ i ∈ insert i0 s, a i k) =
        fun k => a i0 k + ∑ i ∈ s, a i k :=
      funext fun k => Finset.sum_insert hi0
    rw [Finset.sum_insert hi0, hseq]
    exact borelLoopExpansionAtInfinity_add Y R (h i0 (Finset.mem_insert_self i0 s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Cross-multiplication of localized fractions: the tensor of `1/(s*t)` with
`t • q` is the tensor of `1/s` with `q`. -/
theorem borelLoopExpansionAtInfinity_mk_smul_eq
    (s t : ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
    (q : BorelLoopCohomologyRing Y R) :
    (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
      ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
      ⊗ₜ[MvPolynomial Bool R] (t.val • q) =
    (Localization.mk 1 s) ⊗ₜ[MvPolynomial Bool R] q := by
  have hmk_self_t : (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R))
        t.val * Localization.mk 1 t = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self t
  have hmk_mul : Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})) =
      Localization.mk 1 s * Localization.mk 1 t := by
    have hmul := Localization.mk_mul (1 : MvPolynomial Bool R) 1 s t
    rw [hmul, one_mul]
    exact congrArg (Localization.mk 1) (Subtype.ext rfl)
  have hsmul : (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] (t.val • q) =
      t.val • ((Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] q) := by
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  rw [hsmul, TensorProduct.smul_tmul', Algebra.smul_def, hmk_mul, ← mul_assoc,
    mul_comm ((algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R)) t.val)
      (Localization.mk 1 s), mul_assoc, hmk_self_t, mul_one]

/-- Cross-multiplication of localized fractions, other factor: the tensor of
`1/(s*t)` with `s • q` is the tensor of `1/t` with `q`. -/
theorem borelLoopExpansionAtInfinity_mk_smul_eq'
    (s t : ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
    (q : BorelLoopCohomologyRing Y R) :
    (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
      ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
      ⊗ₜ[MvPolynomial Bool R] (s.val • q) =
    (Localization.mk 1 t) ⊗ₜ[MvPolynomial Bool R] q := by
  have hmk_self_s : (algebraMap (MvPolynomial Bool R) (HomogeneousParameterLocalization R))
        s.val * Localization.mk 1 s = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self s
  have hmk_mul : Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})) =
      Localization.mk 1 s * Localization.mk 1 t := by
    have hmul := Localization.mk_mul (1 : MvPolynomial Bool R) 1 s t
    rw [hmul, one_mul]
    exact congrArg (Localization.mk 1) (Subtype.ext rfl)
  have hsmul : (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] (s.val • q) =
      s.val • ((Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
        ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] q) := by
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  rw [hsmul, TensorProduct.smul_tmul', Algebra.smul_def, hmk_mul, ← mul_assoc,
    hmk_self_s, one_mul]

/-- Two localized Borel loops with the same expansion at infinity are equal:
cross-multiplying the denominators gives the same numerator by associativity
of convolution. -/
theorem borelLoopExpansionAtInfinity_eq_of_same
    {v w : LocalizedBorelLoopCohomology Y R} {a : ℤ → BorelCohomologyRing Y R}
    (hv : BorelLoopExpansionAtInfinity Y R v a)
    (hw : BorelLoopExpansionAtInfinity Y R w a) :
    v = w := by
  obtain ⟨⟨N₁, h₁⟩, s, p, hs_inj, hv_eq, hs_conv⟩ := hv
  obtain ⟨⟨N₂, h₂⟩, t, q, ht_inj, hw_eq, ht_conv⟩ := hw
  have hseq_s : (fun k => ((algebraMap (MvPolynomial Bool R)
          (BorelLoopCohomologyRing Y R)) s.val).sum
        (fun j c => c * a (k - (j : ℤ)))) =
      fun k => if 0 ≤ k then p.coeff k.toNat else 0 :=
    funext hs_conv
  have hseq_t : (fun k => ((algebraMap (MvPolynomial Bool R)
          (BorelLoopCohomologyRing Y R)) t.val).sum
        (fun j c => c * a (k - (j : ℤ)))) =
      fun k => if 0 ≤ k then q.coeff k.toNat else 0 :=
    funext ht_conv
  have hcoeff_eq : t.val • p = s.val • q := by
    apply Polynomial.ext_iff.2
    intro n
    rw [Algebra.smul_def, Algebra.smul_def, borelLoopExpansionAtInfinity_coeff_conv Y R,
      borelLoopExpansionAtInfinity_coeff_conv Y R, ← hseq_s, ← hseq_t]
    show ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) t.val).sum
          (fun j c => c * (((algebraMap (MvPolynomial Bool R)
            (BorelLoopCohomologyRing Y R)) s.val).sum
            (fun k d => d * a (((n : ℤ) - (j : ℤ)) - (k : ℤ))))) =
        ((algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)) s.val).sum
          (fun j c => c * (((algebraMap (MvPolynomial Bool R)
            (BorelLoopCohomologyRing Y R)) t.val).sum
            (fun k d => d * a (((n : ℤ) - (j : ℤ)) - (k : ℤ)))))
    rw [← borelLoopExpansionAtInfinity_conv_assoc Y R s t a (n : ℤ),
      ← borelLoopExpansionAtInfinity_conv_assoc Y R t s a (n : ℤ),
      show s.val * t.val = t.val * s.val from mul_comm _ _]
  calc v = (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
          ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] (t.val • p) := by
        rw [hv_eq]
        exact (borelLoopExpansionAtInfinity_mk_smul_eq Y R s t p).symm
    _ = (Localization.mk 1 (⟨s.val * t.val, mul_mem s.2 t.2⟩ :
          ↥(Submonoid.closure {p : MvPolynomial Bool R | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})))
        ⊗ₜ[MvPolynomial Bool R] (s.val • q) := by
        rw [hcoeff_eq]
    _ = w := by
        rw [borelLoopExpansionAtInfinity_mk_smul_eq' Y R s t q, hw_eq]

end HodgeAtoms
