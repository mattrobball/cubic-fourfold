module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- Clearing denominators in the localization away from a nonzero element `d` of a
domain: if `W` times the image of `g` equals the image of `f` times `U` in the
localization, `W` is not divisible by the prime element `π`, and membership in the
prime ideal `𝔭` downstairs is detected by divisibility by `π` upstairs, then some
multiple `s` of `g` outside `𝔭` equals `f` times an element of the domain. -/
theorem exists_mul_eq_and_notMem_of_away_eq {A : Type*} [CommRing A] [IsDomain A]
    {d f g : A} (hd0 : d ≠ 0) {𝔭 : Ideal A} (h𝔭 : 𝔭.IsPrime) (hd : d ∉ 𝔭)
    {π : Localization.Away d} (hπ : Prime π)
    (hcomap : ∀ a : A, algebraMap A (Localization.Away d) a ∈ Ideal.span {π} ↔ a ∈ 𝔭)
    {W U : Localization.Away d} (hW : ¬ π ∣ W)
    (heq : W * algebraMap A (Localization.Away d) g =
      algebraMap A (Localization.Away d) f * U) :
    ∃ s y : A, s ∉ 𝔭 ∧ s * g = f * y := by
  have pow_notMemA : ∀ n : ℕ, d ^ n ∉ 𝔭 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      intro h1
      exact h𝔭.ne_top (Ideal.eq_top_iff_one 𝔭 |>.mpr h1)
    | succ n ih =>
      rw [pow_succ]
      intro hm
      rcases (h𝔭.mul_mem_iff_mem_or_mem).mp hm with h | h
      · exact ih h
      · exact hd h
  have pow_notMemB : ∀ n : ℕ,
      (algebraMap A (Localization.Away d) d) ^ n ∉ Ideal.span {π} := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      intro h1
      have hπspanprime : (Ideal.span {π}).IsPrime :=
        (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      exact hπspanprime.ne_top (Ideal.eq_top_iff_one _ |>.mpr h1)
    | succ n ih =>
      have hπspanprime : (Ideal.span {π}).IsPrime :=
        (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      have hdspan : algebraMap A (Localization.Away d) d ∉ Ideal.span {π} := by
        intro hdmem
        exact hd ((hcomap d).mp hdmem)
      rw [pow_succ]
      intro hm
      rcases (hπspanprime.mul_mem_iff_mem_or_mem).mp hm with h | h
      · exact ih h
      · exact hdspan h
  obtain ⟨n1, a1, ha1⟩ := IsLocalization.Away.surj d W
  obtain ⟨n2, a2, ha2⟩ := IsLocalization.Away.surj d U
  have hinj : Function.Injective (algebraMap A (Localization.Away d)) := by
    apply IsLocalization.injective (M := Submonoid.powers d)
    intro y hy
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y d).mp hy
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n hd0
  have heqB : algebraMap A (Localization.Away d) (a1 * d ^ n2 * g) =
      algebraMap A (Localization.Away d) (f * (a2 * d ^ n1)) := by
    simp only [map_mul, map_pow]
    linear_combination
      -((algebraMap A (Localization.Away d) d) ^ n2 *
          (algebraMap A (Localization.Away d) g)) * ha1 +
        ((algebraMap A (Localization.Away d) f) *
          (algebraMap A (Localization.Away d) d) ^ n1) * ha2 +
        ((algebraMap A (Localization.Away d) d) ^ (n1 + n2)) * heq
  have heqA : a1 * d ^ n2 * g = f * (a2 * d ^ n1) := hinj heqB
  refine ⟨a1 * d ^ n2, a2 * d ^ n1, ?_, by linear_combination heqA⟩
  intro hs
  rcases (h𝔭.mul_mem_iff_mem_or_mem).mp hs with h1 | h2
  · have ha1span : algebraMap A (Localization.Away d) a1 ∈ Ideal.span {π} :=
      (hcomap a1).mpr h1
    rw [← ha1] at ha1span
    have hπspanprime : (Ideal.span {π}).IsPrime :=
      (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    rcases (hπspanprime.mul_mem_iff_mem_or_mem).mp ha1span with hWspan | hdspan'
    · exact hW (Ideal.mem_span_singleton.mp hWspan)
    · exact pow_notMemB n1 hdspan'
  · exact pow_notMemA n2 h2

end HodgeAtoms
