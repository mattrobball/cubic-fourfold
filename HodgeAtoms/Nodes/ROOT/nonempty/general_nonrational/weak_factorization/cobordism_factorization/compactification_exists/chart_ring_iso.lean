module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Support

public section

open AlgebraicGeometry Polynomial

namespace HodgeAtoms

/-- Generation step for `exists_affineBlowUpAlgebra_polynomialRingEquiv_general`:
every element of `B[X]`, where `B` is the `g`-chart blow-up algebra, times a power
of `β (C g)` is in the image of `β` from a power of `J A[X] + (X)`. Proved by
polynomial induction, as in `blowup_line_bundle.lean` (no domain assumption). -/
private theorem polynomial_gen_aux_general {A : Type*} [CommRing A] {J : Ideal A} {g : A}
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

/-- The chart map `lift β` is bijective when every element killed by `β` is
annihilated by a power of `f` (injectivity, coefficient-free) and the generation
property holds (surjectivity). Generic form, so elaboration stays cheap when
`R` is a polynomial ring. -/
private theorem exists_ringEquiv_of_annihilated {R S : Type*} [CommRing R] [CommRing S]
    (β : R →+* S) {I : Ideal R} {f : R} (hf : f ∈ I)
    (hreg : β f ∈ nonZeroDivisors S) (hJ : I.map β = Ideal.span {β f})
    (hann : ∀ (y : R) (n : ℕ), β y = 0 → ∃ M, y * f ^ M = 0)
    (hgen : ∀ x : S, ∃ n, ∃ y ∈ I ^ n, x * (β f) ^ n = β y) :
    ∃ e : affineBlowUpAlgebra I f ≃+* S, ∀ p, e (algebraMap R _ p) = β p := by
  let δ := affineBlowUpAlgebra.lift β hf hreg hJ
  have hδ : δ.comp (algebraMap R (affineBlowUpAlgebra I f)) = β :=
    affineBlowUpAlgebra.lift_comp_algebraMap β hf hreg hJ
  have hinj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, y, hy, hyz⟩ := (affineBlowUpAlgebra.mem_iff hf
      (z : Localization.Away f)).mp z.2
    have hβy : β y = 0 := by
      have h1 := affineBlowUpAlgebra.mul_pow_of_comp_eq β δ hδ z y n hyz
      rw [hz, zero_mul] at h1
      exact h1.symm
    obtain ⟨M, hM⟩ := hann y n hβy
    apply Subtype.ext
    have hu : IsUnit (algebraMap R (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    have hz0 : (z : Localization.Away f) *
        (algebraMap R (Localization.Away f) f) ^ (n + M) = 0 := by
      rw [pow_add, ← mul_assoc, hyz, ← map_pow, ← map_mul, hM, map_zero]
    exact (hu.pow (n + M)).mul_left_eq_zero.mp hz0
  have hsurj : Function.Surjective δ := by
    intro s
    obtain ⟨n, y, hy, hs⟩ := hgen s
    have hu : ∀ n : ℕ, IsUnit (algebraMap R (Localization.Away f) f ^ n) :=
      fun n => (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).pow n
    obtain ⟨v, hv⟩ := hu n
    have hz : (algebraMap R (Localization.Away f) y *
        (v⁻¹ : (Localization.Away f)ˣ)) *
        algebraMap R (Localization.Away f) f ^ n =
        algebraMap R (Localization.Away f) y := by
      rw [← hv, mul_assoc, Units.inv_mul, mul_one]
    let z : affineBlowUpAlgebra I f :=
      ⟨_, (affineBlowUpAlgebra.mem_iff hf _).2 ⟨n, y, hy, hz⟩⟩
    have h1 := affineBlowUpAlgebra.mul_pow_of_comp_eq β δ hδ z y n hz
    exact ⟨z, (mul_cancel_right_mem_nonZeroDivisors (pow_mem hreg n)).1
      (h1.trans hs.symm)⟩
  exact ⟨RingEquiv.ofBijective δ ⟨hinj, hsurj⟩, fun p =>
    congrFun (congrArg DFunLike.coe hδ) p⟩

/-- Annihilation criterion for the chart ring iso: if `β y = 0` then some power
of `C g` annihilates `y`, by comparing coefficients in the chart algebra and
localizing at `g`. -/
private theorem annihilated_of_beta_eq_zero {A : Type*} [CommRing A] {J : Ideal A} {g : A}
      (β : Polynomial A →+* Polynomial (affineBlowUpAlgebra J g))
      (hcoeff : ∀ (p : Polynomial A) (n : ℕ),
        (β p).coeff n = algebraMap A _ (p.coeff n) * (algebraMap A _ g) ^ n) :
      ∀ (y : Polynomial A) (n : ℕ), β y = 0 → ∃ M, y * (Polynomial.C g) ^ M = 0 := by
  intro y n hβy
  have hcoeff0 : ∀ k, algebraMap A (affineBlowUpAlgebra J g) (y.coeff k) *
      (algebraMap A (affineBlowUpAlgebra J g) g) ^ k = 0 := fun k => by
    have h0 := congrArg (fun q : Polynomial (affineBlowUpAlgebra J g) => q.coeff k) hβy
    rw [hcoeff] at h0
    simpa using h0
  have haway : ∀ k, algebraMap A (Localization.Away g) (y.coeff k) *
      (algebraMap A (Localization.Away g) g) ^ k = 0 := fun k => by
    have h2 := congrArg (fun w : affineBlowUpAlgebra J g =>
      (w : Localization.Away g)) (hcoeff0 k)
    simpa using h2
  have hcoeffAway0 : ∀ k, algebraMap A (Localization.Away g) (y.coeff k) = 0 := by
    intro k
    have hu : IsUnit (algebraMap A (Localization.Away g) g) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
    exact (hu.pow k).mul_left_eq_zero.mp (haway k)
  have hm : ∀ k, ∃ m, y.coeff k * g ^ m = 0 := by
    intro k
    by_cases hk : k ∈ y.support
    · have h0 := hcoeffAway0 k
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers g) (Localization.Away g)] at h0
      obtain ⟨⟨s, hs⟩, hsf⟩ := h0
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff s g).mp hs
      exact ⟨m, by rw [hm, mul_comm]; exact hsf⟩
    · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hk]; simp⟩
  choose m hm using hm
  set M := y.support.sup m with hMdef
  have hM : ∀ k, y.coeff k * g ^ M = 0 := by
    intro k
    by_cases hk : k ∈ y.support
    · have hle : m k ≤ M := Finset.le_sup hk
      obtain ⟨e, he⟩ : ∃ e, M = m k + e := ⟨M - m k, by omega⟩
      rw [he, pow_add, ← mul_assoc, hm k, zero_mul]
    · rw [Polynomial.notMem_support_iff.mp hk]; simp
  have hyM : y * (Polynomial.C g) ^ M = 0 := by
    ext k
    rw [← map_pow Polynomial.C, Polynomial.coeff_mul_C, hM k, Polynomial.coeff_zero]
  exact ⟨M, hyM⟩

/-- Key application for `exists_affineBlowUpAlgebra_polynomialRingEquiv_general`:
from the coefficient formula and generation property of `β`, the chart algebra
is a polynomial ring over the `g`-chart algebra. Kept separate so the chart-map
construction elaborates in its own heartbeat budget. -/
private theorem polynomial_key_aux_general {A : Type*} [CommRing A] {J : Ideal A} {g : A}
    (β : Polynomial A →+* Polynomial (affineBlowUpAlgebra J g))
    (hCgI : Polynomial.C g ∈ J.map Polynomial.C ⊔ Ideal.span {Polynomial.X})
    (hreg : β (Polynomial.C g) ∈ nonZeroDivisors (Polynomial (affineBlowUpAlgebra J g)))
    (hJmap : (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}).map β =
      Ideal.span {β (Polynomial.C g)})
    (hgen : ∀ z : Polynomial (affineBlowUpAlgebra J g), ∃ n,
      ∃ y ∈ (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) ^ n,
        z * (β (Polynomial.C g)) ^ n = β y)
    (hcoeff : ∀ (p : Polynomial A) (n : ℕ),
      (β p).coeff n = algebraMap A _ (p.coeff n) * (algebraMap A _ g) ^ n) :
    ∃ e : affineBlowUpAlgebra (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X})
        (Polynomial.C g) ≃+* Polynomial (affineBlowUpAlgebra J g),
      ∀ p, e (algebraMap (Polynomial A) _ p) = β p := by
  exact @exists_ringEquiv_of_annihilated (Polynomial A)
    (Polynomial (affineBlowUpAlgebra J g)) _ _ β _ _ hCgI hreg hJmap
    (annihilated_of_beta_eq_zero β hcoeff) hgen
/-- The chart ring computation without a domain assumption: for any commutative
ring `A`, ideal `J` and `g ∈ J`, the `C g`-chart of the blow-up of `A[X]` along
`J A[X] + (X)` is a polynomial ring over the `g`-chart of `A`. The map
`β : A[X] → B[X]` need not be injective, so injectivity of the chart map is
proved coefficientwise via the blow-up algebra membership characterization. -/
theorem exists_affineBlowUpAlgebra_polynomialRingEquiv_general {A : Type*} [CommRing A]
    {J : Ideal A} {g : A} (hgJ : g ∈ J) :
    ∃ e : affineBlowUpAlgebra (J.map Polynomial.C ⊔ Ideal.span {Polynomial.X})
        (Polynomial.C g) ≃+* Polynomial (affineBlowUpAlgebra J g),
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
  have hgnzdB : algebraMap A (affineBlowUpAlgebra J g) g ∈
      nonZeroDivisors (affineBlowUpAlgebra J g) := by
    rw [mem_nonZeroDivisors_iff]
    have hu : IsUnit (algebraMap A (Localization.Away g) g) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
    constructor
    · intro b hb
      apply Subtype.ext
      have h2 : algebraMap A (Localization.Away g) g * (b : Localization.Away g) = 0 := by
        have h3 := congrArg (affineBlowUpAlgebra J g).val hb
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
        have h3 := congrArg (affineBlowUpAlgebra J g).val hb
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
  have hgen := polynomial_gen_aux_general hgJ β hβC hβX
  have key := polynomial_key_aux_general β hCgI hreg hJmap hgen hcoeff
  obtain ⟨e, he⟩ := key
  refine ⟨e, ?_, ?_⟩
  · intro a
    rw [he (Polynomial.C a), hβC]
  · rw [he Polynomial.X, hβX]

end HodgeAtoms
