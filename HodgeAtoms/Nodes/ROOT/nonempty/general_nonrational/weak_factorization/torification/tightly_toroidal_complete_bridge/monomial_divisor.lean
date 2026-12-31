module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.unit_of_span_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.prime_pow_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.height_one_dvd
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Choose

public section

namespace HodgeAtoms

/-- Monomial divisor step for the tightly toroidal complete bridge: in a local Noetherian
integrally closed domain `A`, an element `f` dividing a monomial `χ t` (for `t` in an
additive submonoid `S` of `ℤ ^ n` cut out by finitely many linear forms `l j`) is a unit
times a monomial, provided the following interface holds (the input JOB 2 supplies from
flatness over the monoid algebra and the facet primes): each facet prime is prime of
height one, is detected in the localization away from a facet monomial by a prime element
`π j`, monomials factor in that localization as `π j ^ l j x` times a unit not divisible
by `π j`, every prime containing `χ t` contains a facet prime, and the flatness conclusion
that an element divisible by `π j ^ b j` in every localization lies in the monomial ideal
cut out by the bounds `b`. -/
theorem exists_unit_mul_monomial_of_dvd_monomial {A J : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Fintype J] {n : ℕ}
    {l : J → (Fin n → ℤ) →+ ℤ} {S : AddSubmonoid (Fin n → ℤ)}
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    {χ : ∀ x, x ∈ S → A} (hχne : ∀ x hx, χ x hx ≠ 0)
    {𝔭 : J → Ideal A} (h𝔭prime : ∀ j, (𝔭 j).IsPrime)
    (h𝔭height : ∀ j, (𝔭 j).height = 1)
    {s : J → Fin n → ℤ} (hsS : ∀ j, s j ∈ S)
    {π : ∀ j, Localization.Away (χ (s j) (hsS j))} (hπ : ∀ j, Prime (π j))
    (hcomap : ∀ j, ∀ a : A,
      algebraMap A (Localization.Away (χ (s j) (hsS j))) a ∈ Ideal.span {π j} ↔ a ∈ 𝔭 j)
    (hχfact : ∀ j, ∀ x, ∀ hx : x ∈ S, ∃ u : Localization.Away (χ (s j) (hsS j)),
      algebraMap A (Localization.Away (χ (s j) (hsS j))) (χ x hx) =
        (π j) ^ ((l j x).toNat) * u ∧ ¬ (π j) ∣ u)
    (hmin : ∀ (q : Ideal A), q.IsPrime → ∀ (t : Fin n → ℤ), ∀ ht : t ∈ S,
      χ t ht ∈ q → ∃ j, 𝔭 j ≤ q)
    (hflat : ∀ (b : J → ℕ) (a : A),
      (∀ j, (π j) ^ (b j) ∣
        algebraMap A (Localization.Away (χ (s j) (hsS j))) a) →
      a ∈ Ideal.span {y : A | ∃ x, ∃ hx : x ∈ S,
        (∀ j, (b j : ℤ) ≤ l j x) ∧ y = χ x hx})
    {t : Fin n → ℤ} (ht : t ∈ S) {f : A} (hf : f ∣ χ t ht) :
    ∃ x, ∃ hx : x ∈ S, ∃ u : Aˣ, f = (u : A) * χ x hx := by
  have hfne : f ≠ 0 := by
    intro hf0
    obtain ⟨c, hc⟩ := hf
    rw [hf0] at hc
    simp at hc
    exact hχne t ht hc
  have hexp : ∀ j, ∃ b ≤ (l j t).toNat, ∃ W : Localization.Away (χ (s j) (hsS j)),
      algebraMap A (Localization.Away (χ (s j) (hsS j))) f = (π j) ^ b * W ∧
        ¬ (π j) ∣ W := by
    intro j
    have : IsDomain (Localization.Away (χ (s j) (hsS j))) :=
      Localization.Away.isDomain (hχne _ _)
    obtain ⟨U, hUfact, hU⟩ := hχfact j t ht
    obtain ⟨c, hc⟩ := hf
    have hfdvd : algebraMap A (Localization.Away (χ (s j) (hsS j))) f ∣
        algebraMap A (Localization.Away (χ (s j) (hsS j))) (χ t ht) :=
      ⟨algebraMap A (Localization.Away (χ (s j) (hsS j))) c, by rw [hc, map_mul]⟩
    exact exists_prime_pow_mul_not_dvd_of_dvd (hπ j) hUfact hU hfdvd
  choose b hbN W hfW hW using hexp
  have hdj : ∀ j, χ (s j) (hsS j) ∉ 𝔭 j := by
    intro j hjmem
    have hspanmem : algebraMap A (Localization.Away (χ (s j) (hsS j))) (χ (s j) (hsS j)) ∈
        Ideal.span {π j} := (hcomap j _).mpr hjmem
    have hunit := IsLocalization.Away.algebraMap_isUnit (χ (s j) (hsS j))
      (S := Localization.Away (χ (s j) (hsS j)))
    obtain ⟨u, hu⟩ := hunit
    rw [← hu] at hspanmem
    have htop : Ideal.span {π j} = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hmem : ((u⁻¹ : (Localization.Away (χ (s j) (hsS j)))ˣ) :
            Localization.Away (χ (s j) (hsS j))) *
          (u : Localization.Away (χ (s j) (hsS j))) ∈ Ideal.span {π j} :=
        Ideal.mul_mem_left _ _ hspanmem
      rwa [Units.inv_mul] at hmem
    have hprime : (Ideal.span {π j}).IsPrime :=
      (Ideal.span_singleton_prime (hπ j).ne_zero).mpr (hπ j)
    exact hprime.ne_top htop
  have hgen_dvd : ∀ x, ∀ hx : x ∈ S, (∀ j, (b j : ℤ) ≤ l j x) → f ∣ χ x hx := by
    intro x hx hxge
    have hxmem : χ x hx ∈ Ideal.span {f} := by
      apply mem_span_singleton_of_away_prime_pow hfne h𝔭prime
        (d := fun j => χ (s j) (hsS j)) (fun j => hχne _ _) hdj hπ hcomap hfW hW
      · intro j
        obtain ⟨u, hu, -⟩ := hχfact j x hx
        have hble : b j ≤ (l j x).toNat := by
          have h1 : (b j : ℤ) ≤ l j x := hxge j
          omega
        rw [hu]
        exact (pow_dvd_pow (π j) hble).trans (dvd_mul_right _ _)
      · intro q hqprime hqheight
        by_cases hχt : χ t ht ∈ q
        · left
          obtain ⟨j, hjle⟩ := hmin q hqprime t ht hχt
          refine ⟨j, ?_⟩
          have : (𝔭 j).IsPrime := h𝔭prime j
          have : (𝔭 j).FiniteHeight := ⟨by simp [h𝔭height j]⟩
          exact Ideal.eq_of_le_of_height_le (𝔭 j) hjle (by rw [hqheight, h𝔭height j])
        · right
          intro hfmem
          obtain ⟨c, hc⟩ := hf
          apply hχt
          rw [hc]
          exact Ideal.mul_mem_right _ _ hfmem
    exact Ideal.mem_span_singleton.mp hxmem
  have hfmem : f ∈ Ideal.span {y : A | ∃ x, ∃ hx : x ∈ S,
      (∀ j, (b j : ℤ) ≤ l j x) ∧ y = χ x hx} := by
    apply hflat b f
    intro j
    exact ⟨W j, hfW j⟩
  have hblet : ∀ j, (b j : ℤ) ≤ l j t := by
    intro j
    have h1 : b j ≤ (l j t).toNat := hbN j
    have h2 : 0 ≤ l j t := (hS t).mp ht j
    omega
  set ι := {x : Fin n → ℤ // x ∈ S ∧ ∀ j, (b j : ℤ) ≤ l j x} with hι
  have : Nonempty ι := ⟨⟨t, ht, hblet⟩⟩
  have hseteq : {y : A | ∃ x, ∃ hx : x ∈ S, (∀ j, (b j : ℤ) ≤ l j x) ∧ y = χ x hx} =
      Set.range (fun i : ι => χ i.1 i.2.1) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxge, rfl⟩
      exact ⟨⟨x, hx, hxge⟩, rfl⟩
    · rintro ⟨⟨x, hx, hxge⟩, rfl⟩
      exact ⟨x, hx, hxge, rfl⟩
  have hspan : Ideal.span {f} = Ideal.span (Set.range (fun i : ι => χ i.1 i.2.1)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rw [Set.singleton_subset_iff]
      rw [hseteq] at hfmem
      exact hfmem
    · rw [Ideal.span_le]
      rintro y ⟨i, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hgen_dvd i.1 i.2.1 i.2.2)
  exact (exists_unit_mul_of_span_singleton_eq_span_range
    (fun (i : ι) => hgen_dvd i.1 i.2.1 i.2.2) hspan).elim (fun (i : ι) hi =>
      hi.elim (fun (u : Aˣ) hu => ⟨i.1, i.2.1, u, hu⟩))

end HodgeAtoms
