module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_algebra_equiv
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Support

public section

open AlgebraicGeometry Polynomial

namespace HodgeAtoms

/-- Generation step for `exists_affineBlowUpAlgebra_polynomial_ringEquiv`: every element of
`B[X]`, where `B` is the `g`-chart blow-up algebra, times a power of `β (C g)` is in the
image of `β` from a power of `J A[X] + (X)`. Proved by polynomial induction: constants by
the membership characterization of the blow-up algebra, sums and monomials by multiplying
witnesses into the right ideal power. -/
private theorem polynomial_gen_aux {A : Type*} [CommRing A] [IsDomain A] {J : Ideal A} {g : A}
    (hgJ : g ∈ J) (β : Polynomial A →+* Polynomial (affineBlowUpAlgebra J g))
    (hβC : ∀ a : A, β (Polynomial.C a) = Polynomial.C (algebraMap A _ a))
    (hβX : β Polynomial.X = Polynomial.C (algebraMap A _ g) * Polynomial.X) :
    ∀ z : Polynomial (affineBlowUpAlgebra J g), ∃ n,
      ∃ y ∈ (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) ^ n,
        z * (β (Polynomial.C g)) ^ n = β y := by
  have hCgI : Polynomial.C g ∈ J.map Polynomial.C ⊔ Ideal.span {Polynomial.X} :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hgJ)
  have hXI : Polynomial.X ∈ J.map Polynomial.C ⊔ Ideal.span {Polynomial.X} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hpow : ∀ n : ℕ, (J.map Polynomial.C) ^ n ≤
      (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mono ih le_sup_left
  intro z
  induction z using Polynomial.induction_on with
  | C b =>
    obtain ⟨n, x, hx, hxb⟩ :=
      (affineBlowUpAlgebra.mem_iff hgJ (b : Localization.Away g)).mp b.property
    refine ⟨n, Polynomial.C x, ?_, ?_⟩
    · have h1 : Polynomial.C x ∈ (J.map Polynomial.C) ^ n := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hx
      exact hpow n h1
    · rw [hβC x, hβC g, ← map_pow Polynomial.C (algebraMap A _ g) n,
        ← map_mul Polynomial.C]
      congr 1
      apply Subtype.ext
      simpa using hxb
  | add p q ihp ihq =>
    obtain ⟨n₁, y₁, hy₁, hp⟩ := ihp
    obtain ⟨n₂, y₂, hy₂, hq⟩ := ihq
    refine ⟨n₁ + n₂, y₁ * (Polynomial.C g) ^ n₂ + y₂ * (Polynomial.C g) ^ n₁, ?_, ?_⟩
    · apply add_mem
      · rw [pow_add]
        exact Ideal.mul_mem_mul hy₁ (Ideal.pow_mem_pow hCgI n₂)
      · rw [add_comm n₁ n₂, pow_add]
        exact Ideal.mul_mem_mul hy₂ (Ideal.pow_mem_pow hCgI n₁)
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq, pow_add]
      ring
  | monomial n a ih =>
    obtain ⟨n₁, y₁, hy₁, h1⟩ := ih
    refine ⟨n₁ + 1, y₁ * Polynomial.X, ?_, ?_⟩
    · rw [pow_succ]
      exact Ideal.mul_mem_mul hy₁ hXI
    · rw [map_mul, ← h1, hβX, hβC g, pow_succ Polynomial.X n,
        pow_succ (Polynomial.C (algebraMap A _ g)) n₁]
      ring


/-- Key application for `exists_affineBlowUpAlgebra_polynomial_ringEquiv`: from the four
hypotheses of `exists_affineBlowUpAlgebra_ringEquiv`, the chart algebra of `A[X]` at `C g`
is the polynomial ring over the chart algebra of `A`. Kept as a separate lemma so that the
application elaborates in its own heartbeat budget. -/
private theorem polynomial_key_aux {A : Type*} [CommRing A] [IsDomain A] {J : Ideal A} {g : A}
    (β : Polynomial A →+* Polynomial (affineBlowUpAlgebra J g))
    (hinjβ : Function.Injective β)
    (hCgI : Polynomial.C g ∈ J.map Polynomial.C ⊔ Ideal.span {Polynomial.X})
    (hreg : β (Polynomial.C g) ∈ nonZeroDivisors (Polynomial (affineBlowUpAlgebra J g)))
    (hJmap : (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}).map β =
      Ideal.span {β (Polynomial.C g)})
    (hgen : ∀ z : Polynomial (affineBlowUpAlgebra J g), ∃ n,
      ∃ y ∈ (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) ^ n,
        z * (β (Polynomial.C g)) ^ n = β y) :
    ∃ e : affineBlowUpAlgebra (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X})
        (Polynomial.C g) ≃+* Polynomial (affineBlowUpAlgebra J g),
      ∀ p, e (algebraMap (Polynomial A) _ p) = β p :=
  @exists_affineBlowUpAlgebra_ringEquiv (Polynomial A)
    (Polynomial (affineBlowUpAlgebra J g)) _ _ β hinjβ
    (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) (Polynomial.C g)
    hCgI hreg hJmap hgen

/-- The affine chart algebra computation for the AKMW cobordism blow-up: for an integral
domain `A`, an ideal `J` and a nonzero `g ∈ J`, the `C g`-chart of the blow-up of `A[X]`
along `J A[X] + (X)` is a polynomial ring over the `g`-chart of the blow-up of `A` along
`J`, namely `A[J/g][X]`, where the chart coordinate `X` of the polynomial ring maps to
`C (g) * X`. This is the local computation showing that, near `t = 0`, the relevant part of
the blow-up of `X₂ × P¹` is a line bundle over the strict transform `X₁`. -/
theorem exists_affineBlowUpAlgebra_polynomial_ringEquiv {A : Type*} [CommRing A] [IsDomain A]
    {J : Ideal A} {g : A} (hgJ : g ∈ J) (hg : g ≠ 0) :
    ∃ e : affineBlowUpAlgebra (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) (Polynomial.C g) ≃+*
        Polynomial (affineBlowUpAlgebra J g),
      (∀ a : A, e (algebraMap (Polynomial A) _ (Polynomial.C a)) =
        Polynomial.C (algebraMap A _ a)) ∧
      e (algebraMap (Polynomial A) _ Polynomial.X) =
        Polynomial.C (algebraMap A _ g) * Polynomial.X := by
  let β : Polynomial A →+* Polynomial (affineBlowUpAlgebra J g) :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap A _))
      (Polynomial.C (algebraMap A _ g) * Polynomial.X)
  have hβC : ∀ a : A, β (Polynomial.C a) = Polynomial.C (algebraMap A _ a) := by
    intro a
    show Polynomial.eval₂ _ _ (Polynomial.C a) = _
    rw [Polynomial.eval₂_C]
    rfl
  have hβX : β Polynomial.X = Polynomial.C (algebraMap A _ g) * Polynomial.X := by
    show Polynomial.eval₂ _ _ Polynomial.X = _
    exact Polynomial.eval₂_X ..
  have hinjAway : Function.Injective (algebraMap A (Localization.Away g)) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hg))
  have hinj : Function.Injective (algebraMap A (affineBlowUpAlgebra J g)) := by
    intro a b h
    apply hinjAway
    have h2 := congrArg (fun z : affineBlowUpAlgebra J g => (z : Localization.Away g)) h
    simpa using h2
  have hgnzdB : algebraMap A (affineBlowUpAlgebra J g) g ∈
      nonZeroDivisors (affineBlowUpAlgebra J g) := by
    rw [mem_nonZeroDivisors_iff]
    have hu : IsUnit (algebraMap A (Localization.Away g) g) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
    constructor
    · intro b hb
      apply Subtype.ext
      have h2 : algebraMap A (Localization.Away g) g * (b : Localization.Away g) = 0 := by
        have h3 := congrArg (Subalgebra.val (affineBlowUpAlgebra J g)) hb
        simp only [map_mul, map_zero] at h3
        have hcoe : (affineBlowUpAlgebra J g).val
            (algebraMap A (affineBlowUpAlgebra J g) g) =
            algebraMap A (Localization.Away g) g := rfl
        rw [hcoe] at h3
        exact h3
      have h4 : (b : Localization.Away g) = 0 := hu.mul_right_eq_zero.mp h2
      simpa using h4
    · intro b hb
      apply Subtype.ext
      have h2 : (b : Localization.Away g) * algebraMap A (Localization.Away g) g = 0 := by
        have h3 := congrArg (Subalgebra.val (affineBlowUpAlgebra J g)) hb
        simp only [map_mul, map_zero] at h3
        have hcoe : (affineBlowUpAlgebra J g).val
            (algebraMap A (affineBlowUpAlgebra J g) g) =
            algebraMap A (Localization.Away g) g := rfl
        rw [hcoe] at h3
        exact h3
      have h4 : (b : Localization.Away g) = 0 := hu.mul_left_eq_zero.mp h2
      simpa using h4
  have hcoeff : ∀ (p : Polynomial A) (n : ℕ),
      (β p).coeff n = algebraMap A _ (p.coeff n) * (algebraMap A _ g) ^ n := by
    intro p n
    have hsum : β p = ∑ i ∈ p.support,
        Polynomial.C (algebraMap A _ (p.coeff i) * (algebraMap A _ g) ^ i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hβC, map_pow, hβX, mul_pow, ← map_pow Polynomial.C, ← mul_assoc,
        ← map_mul Polynomial.C]
    rw [hsum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hik
        simp [show n ≠ i from fun h => hik h.symm]
      · intro h
        exact absurd hn h
    · have hc : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hc, map_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro i hi
      simp [show n ≠ i from fun h => hn (h ▸ hi)]
  have hinjβ : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    ext n
    have h0 := congrArg (fun q : Polynomial (affineBlowUpAlgebra J g) => q.coeff n) hp
    rw [hcoeff] at h0
    simp only [Polynomial.coeff_zero] at h0
    have hc : algebraMap A (affineBlowUpAlgebra J g) (p.coeff n) = 0 :=
      (mem_nonZeroDivisors_iff.mp (pow_mem hgnzdB n)).2 _ h0
    have hcn : p.coeff n = 0 := hinj (by rw [hc, map_zero])
    simp [hcn]
  have hreg : β (Polynomial.C g) ∈
      nonZeroDivisors (Polynomial (affineBlowUpAlgebra J g)) := by
    rw [hβC, mem_nonZeroDivisors_iff]
    constructor
    · intro q hq
      ext n
      have h0 := congrArg (fun r : Polynomial (affineBlowUpAlgebra J g) => r.coeff n) hq
      rw [Polynomial.coeff_C_mul] at h0
      simp only [Polynomial.coeff_zero] at h0
      have hc : q.coeff n = 0 := (mem_nonZeroDivisors_iff.mp hgnzdB).1 _ h0
      simp [hc]
    · intro q hq
      ext n
      have h0 := congrArg (fun r : Polynomial (affineBlowUpAlgebra J g) => r.coeff n) hq
      rw [Polynomial.coeff_mul_C] at h0
      simp only [Polynomial.coeff_zero] at h0
      have hc : q.coeff n = 0 := (mem_nonZeroDivisors_iff.mp hgnzdB).2 _ h0
      simp [hc]
  have hfrac : ∀ x ∈ J, algebraMap A (affineBlowUpAlgebra J g) x ∈
      Ideal.span {algebraMap A (affineBlowUpAlgebra J g) g} := by
    intro x hx
    rw [Ideal.mem_span_singleton]
    refine ⟨affineBlowUpAlgebra.frac hx, ?_⟩
    apply Subtype.ext
    calc ((algebraMap A _ x : affineBlowUpAlgebra J g) : Localization.Away g)
        = algebraMap A (Localization.Away g) x *
            (IsLocalization.Away.invSelf g * algebraMap A (Localization.Away g) g) := by
          show algebraMap A (Localization.Away g) x = algebraMap A (Localization.Away g) x *
            (IsLocalization.Away.invSelf g * algebraMap A (Localization.Away g) g)
          rw [mul_comm (IsLocalization.Away.invSelf g) (algebraMap A (Localization.Away g) g),
            IsLocalization.Away.mul_invSelf, mul_one]
      _ = algebraMap A (Localization.Away g) g *
            (algebraMap A (Localization.Away g) x * IsLocalization.Away.invSelf g) := by ring
      _ = ((algebraMap A _ g * affineBlowUpAlgebra.frac hx :
            affineBlowUpAlgebra J g) : Localization.Away g) := by simp
  have hJmapB : J.map (algebraMap A (affineBlowUpAlgebra J g)) =
      Ideal.span {algebraMap A (affineBlowUpAlgebra J g) g} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => hfrac x hx
    · rw [Ideal.span_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact Ideal.mem_map_of_mem _ hgJ
  have hcomp : β.comp Polynomial.C =
      Polynomial.C.comp (algebraMap A (affineBlowUpAlgebra J g)) :=
    RingHom.ext fun a => hβC a
  have hJmap : (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}).map β =
      Ideal.span {β (Polynomial.C g)} := by
    have hle : Ideal.span {β Polynomial.X} ≤ Ideal.span {β (Polynomial.C g)} := by
      rw [Ideal.span_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, hβX, hβC]
      exact Ideal.mem_span_singleton.mpr ⟨Polynomial.X, rfl⟩
    rw [hβC] at hle
    calc (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}).map β
        = (J.map (algebraMap A _)).map Polynomial.C ⊔ Ideal.span {β Polynomial.X} := by
          rw [Ideal.map_sup, Ideal.map_map, hcomp, ← Ideal.map_map, Ideal.map_span]
          simp
      _ = Ideal.span {β (Polynomial.C g)} := by
          rw [hJmapB, Ideal.map_span, Set.image_singleton, hβC]
          exact sup_eq_left.mpr hle
  have hCgI : Polynomial.C g ∈ J.map Polynomial.C ⊔ Ideal.span {Polynomial.X} :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hgJ)
  have hgen := polynomial_gen_aux hgJ β hβC hβX
  have key := polynomial_key_aux β hinjβ hCgI hreg hJmap hgen
  obtain ⟨e, he⟩ := key
  have heC : ∀ a : A, e (algebraMap (Polynomial A) _ (Polynomial.C a)) =
      Polynomial.C (algebraMap A _ a) :=
    fun a => (he (Polynomial.C a)).trans (hβC a)
  have heX : e (algebraMap (Polynomial A) _ Polynomial.X) =
      Polynomial.C (algebraMap A _ g) * Polynomial.X :=
    (he Polynomial.X).trans hβX
  exact ⟨e, heC, heX⟩

end HodgeAtoms
