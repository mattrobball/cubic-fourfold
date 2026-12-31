module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.FractionRing

public section

namespace HodgeAtoms.Stack

universe u

/-- A flat local homomorphism from a discrete valuation ring whose extension of the maximal
ideal is the maximal ideal of the target induces a map on fraction fields preserving
`Ring.ordFrac`, and the target is a discrete valuation ring. -/
@[blueprint "birational_alg_space.open_order.scheme_order.open_ordhom_compatibility.pullback_order.dvr_flat_local"]
theorem ordFrac_eq_of_flat_local_dvr {A B : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (φ : A →+* B) [IsLocalHom φ] (hFlat : φ.Flat)
    (hMax : (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B) :
    ∃ (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (F : FractionRing A →+* FractionRing B),
      (∀ z : A, F (algebraMap A (FractionRing A) z) =
        algebraMap B (FractionRing B) (φ z)) ∧
      (∀ y : FractionRing A, Ring.ordFrac B (F y) = Ring.ordFrac A y) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hmaxA : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hmaxB : IsLocalRing.maximalIdeal B = Ideal.span {φ ϖ} := by
    rw [← hMax, hmaxA, Ideal.map_span, Set.image_singleton]
  -- A flat map carries nonzero divisors to nonzero divisors.
  have hφnzd : ∀ {a : A}, a ∈ nonZeroDivisors A → φ a ∈ nonZeroDivisors B := by
    intro a ha
    let := φ.toAlgebra
    have : Module.Flat A B := hFlat
    have hreg : IsSMulRegular B a := Module.Flat.isSMulRegular_of_nonZeroDivisors ha
    rw [mem_nonZeroDivisors_iff_right]
    intro q hq
    apply hreg
    change φ a * q = φ a * 0
    rw [mul_zero, mul_comm, hq]
  have hτnzd : φ ϖ ∈ nonZeroDivisors B :=
    hφnzd (mem_nonZeroDivisors_of_ne_zero hϖ0)
  -- `B` is a domain: Krull intersection, as every nonzero element is a
  -- unit times a power of `φ ϖ`.
  have hdom : IsDomain B := by
    classical
    have hpow : ∀ n : ℕ, IsLocalRing.maximalIdeal B ^ n = Ideal.span {(φ ϖ) ^ n} :=
      fun n => by rw [hmaxB, Ideal.span_singleton_pow]
    have hbot : ⨅ n : ℕ, IsLocalRing.maximalIdeal B ^ n = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _
        (IsLocalRing.maximalIdeal.isMaximal B).ne_top
    have key : ∀ x : B, x ≠ 0 → ∃ (n : ℕ) (u : B), IsUnit u ∧ x = (φ ϖ) ^ n * u := by
      intro x hx
      have hex : ∃ n : ℕ, x ∉ IsLocalRing.maximalIdeal B ^ n := by
        by_contra h
        push Not at h
        have hmem : x ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal B ^ n :=
          (Submodule.mem_iInf _).mpr h
        rw [hbot] at hmem
        exact hx (by simpa using hmem)
      have hN : x ∉ IsLocalRing.maximalIdeal B ^ Nat.find hex := Nat.find_spec hex
      have hN0 : Nat.find hex ≠ 0 := by
        intro h
        rw [h, pow_zero, Ideal.one_eq_top] at hN
        exact hN Submodule.mem_top
      obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hxk : x ∈ IsLocalRing.maximalIdeal B ^ k := by
        by_contra hcon
        have hle : Nat.find hex ≤ k := Nat.find_le hcon
        omega
      rw [hpow] at hxk
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hxk
      refine ⟨k, a, ?_, by rw [← ha]; ring⟩
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hamem
      rw [hmaxB, Ideal.mem_span_singleton'] at hamem
      obtain ⟨b, hb⟩ := hamem
      rw [hk, hpow] at hN
      exact hN (Ideal.mem_span_singleton'.mpr ⟨b, by rw [← ha, ← hb]; ring⟩)
    have : NoZeroDivisors B := by
      refine ⟨fun {a b} hab => ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨n, u, hu, rfl⟩ := key a hcon.1
      obtain ⟨m, v, hv, rfl⟩ := key b hcon.2
      refine (hu.mul hv).ne_zero
        ((mem_nonZeroDivisors_iff.mp (pow_mem hτnzd (n + m))).2 (u * v) ?_)
      linear_combination hab
    exact NoZeroDivisors.to_isDomain B
  have : IsDomain B := hdom
  have hτ0 : φ ϖ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hτnzd
  have hφne : ∀ {a : A}, a ≠ 0 → φ a ≠ 0 := fun ha =>
    mem_nonZeroDivisors_iff_ne_zero.mp (hφnzd (mem_nonZeroDivisors_of_ne_zero ha))
  have hφinj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    exact hφne (sub_ne_zero.mpr hne) (by simp [map_sub, hxy])
  -- `B` is not a field, and its maximal ideal is principal, so `B` is a DVR.
  have hnotfield : ¬ IsField B := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmaxB]
    intro h
    apply hτ0
    have hmem : φ ϖ ∈ (⊥ : Ideal B) := h ▸ Ideal.mem_span_singleton_self _
    simpa using hmem
  have hprincipal : (IsLocalRing.maximalIdeal B).IsPrincipal :=
    { principal := ⟨φ ϖ, hmaxB⟩ }
  have hdvr : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B hnotfield).out 5 1).mp hprincipal
  have : IsDiscreteValuationRing B := hdvr
  have hτirr : Irreducible (φ ϖ) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hτ0 hmaxB
  -- The induced map on fraction fields.
  let g : A →+* FractionRing B := (algebraMap B (FractionRing B)).comp φ
  have hg : Function.Injective g :=
    (IsFractionRing.injective B (FractionRing B)).comp hφinj
  have hord_alg : ∀ x : A,
      Ring.ordFrac B (algebraMap B (FractionRing B) (φ x)) =
        Ring.ordFrac A (algebraMap A (FractionRing A) x) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    obtain ⟨n, u, hx⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    have hφx : φ x = φ (u : A) * (φ ϖ) ^ n := by rw [hx, map_mul, map_pow]
    have huB : IsUnit (φ (u : A)) := u.isUnit.map φ
    have eA : Ring.ordFrac A (algebraMap A (FractionRing A) x) =
        (WithZero.exp 1 : WithZero (Multiplicative ℤ)) ^ n := by
      rw [hx]
      simp only [map_mul, map_pow, Ring.ordFrac_of_isUnit u.isUnit,
        Ring.ordFrac_irreducible hϖ, one_mul]
    have eB : Ring.ordFrac B (algebraMap B (FractionRing B) (φ x)) =
        (WithZero.exp 1 : WithZero (Multiplicative ℤ)) ^ n := by
      rw [hφx]
      simp only [map_mul, map_pow, Ring.ordFrac_of_isUnit huB,
        Ring.ordFrac_irreducible hτirr, one_mul]
    rw [eA, eB]
  refine ⟨hdom, hdvr, IsFractionRing.lift hg, ?_, ?_⟩
  · intro z
    rw [IsFractionRing.lift_algebraMap hg]
    rfl
  · intro y
    obtain ⟨x, z, _hz, hy⟩ := IsFractionRing.div_surjective A y
    rw [← hy]
    simp only [map_div₀, IsFractionRing.lift_algebraMap hg]
    have hgx : ∀ w : A, g w = algebraMap B (FractionRing B) (φ w) := fun _ => rfl
    rw [hgx x, hgx z, hord_alg x, hord_alg z]

end HodgeAtoms.Stack
