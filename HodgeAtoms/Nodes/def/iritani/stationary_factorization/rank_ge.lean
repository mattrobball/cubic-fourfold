module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {G : Type*} [AddCommMonoid G] {T : TwistData G}

/-- All exponents of a series have rank at least `a`. -/
def TwistSeries.RankGE (rk : G →+ ℤ) (a : ℤ) (f : TwistSeries T) : Prop :=
  ∀ g, f.coeff g ≠ 0 → a ≤ rk g

namespace TwistSeries.RankGE

variable {rk : G →+ ℤ} {a b : ℤ} {f g : TwistSeries T}

theorem of_forall (h : ∀ s, f.coeff s ≠ 0 → a ≤ rk s) : RankGE rk a f := h

theorem coeff_eq_zero (h : RankGE rk a f) {s : G} (hs : rk s < a) : f.coeff s = 0 := by
  by_contra h0
  exact absurd (h s h0) (not_le.mpr hs)

theorem mono (h : RankGE rk a f) (hab : b ≤ a) : RankGE rk b f := fun s hs => hab.trans (h s hs)

theorem add (hf : RankGE rk a f) (hg : RankGE rk a g) : RankGE rk a (f + g) := by
  intro s hs
  by_contra hlt
  rw [not_le] at hlt
  exact hs (by rw [coeff_add, hf.coeff_eq_zero hlt, hg.coeff_eq_zero hlt, add_zero])

theorem mul (hf : RankGE rk a f) (hg : RankGE rk b g) : RankGE rk (a + b) (f * g) := by
  intro s hs
  obtain ⟨p, hp, h1, h2⟩ := exists_of_coeff_mul_ne_zero _ _ s hs
  obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hp
  rw [← h3, map_add]
  exact add_le_add (hf _ h1) (hg _ h2)

theorem of_nonneg (h : ∀ s ∈ T.K, 0 ≤ rk s) (f : TwistSeries T) : RankGE rk 0 f := by
  intro s hs
  refine h s ?_
  by_contra h0
  exact hs (f.coeff_eq_zero s fun h' => h0 h'.1)

/-- If `a` is the rank of `s` and `0` is the only exponent of rank zero, then the coefficient at
`s` of a product with a series of rank at least `a` only involves the constant term. -/
theorem coeff_mul_left (hpos : ∀ s ∈ T.K, s ≠ 0 → 0 < rk s) {s : G}
    (hf : RankGE rk (rk s) f) (g : TwistSeries T) :
    (g * f).coeff s = g.coeff 0 * f.coeff s := by
  by_cases hs : s ∈ T.K ∧ T.good s
  swap
  · rw [TwistSeries.coeff_eq_zero _ s hs, TwistSeries.coeff_eq_zero _ s hs, mul_zero]
  rw [coeff_mul _ _ hs, Finset.sum_eq_single (0, s)]
  · rw [T.sgn_zero_left, one_mul]
  · rintro ⟨a, b⟩ hp hne
    obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hp
    dsimp only at h1 h2 h3 ⊢
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext rfl ((zero_add b).symm.trans h3))
    have h4 : rk b < rk s := by
      have := hpos a h1 ha
      rw [← h3, map_add]
      omega
    rw [hf.coeff_eq_zero h4, mul_zero]
  · intro h
    exact absurd ((T.mem_anti _ _).mpr ⟨T.K.zero_mem, hs.1, zero_add s⟩) h

end TwistSeries.RankGE

variable {I : Type*} [LinearOrder I]

omit [LinearOrder I] in
theorem exists_eq_single_of_degree_eq_one (P : I →₀ ℕ) (h : P.degree = 1) :
    ∃ i, P = Finsupp.single i 1 := by
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hP
  have hle : Finsupp.single i 1 ≤ P := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have h1 : P - Finsupp.single i 1 + Finsupp.single i 1 = P := tsub_add_cancel_of_le hle
  have h2 := congrArg Finsupp.degree h1
  rw [map_add, Finsupp.degree_single, h] at h2
  have h3 : P - Finsupp.single i 1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  exact ⟨i, by rw [← h1, h3, zero_add]⟩

/-- Changing letters of positive rank by series of rank at least `n` changes a monomial of degree
`k ≥ 1` by a series of rank at least `n + k - 1`. -/
theorem rankGE_superMonomial_sub {rk : G →+ ℤ} (x x' : I → TwistSeries T) (n : ℤ)
    (hx : ∀ i, (x i).RankGE rk 1) (hx' : ∀ i, (x' i).RankGE rk 1)
    (hd : ∀ i, (x' i - x i).RankGE rk n) (P : I →₀ ℕ) :
    (superMonomial x' P - superMonomial x P).RankGE rk (n + P.degree - 1) := by
  have hdeg : ∀ P : I →₀ ℕ, (superMonomial x P).RankGE rk P.degree := fun P =>
    degree_le_rank_of_superMonomial (fun i g hg => by have := hx i g hg; omega) P
  refine superMonomial_induction (p := fun P =>
    (superMonomial x' P - superMonomial x P).RankGE rk (n + P.degree - 1)) ?_ ?_ P
  · rw [superMonomial_zero, superMonomial_zero, sub_self]
    exact fun s hs => absurd rfl hs
  · intro P i hi ih
    rw [superMonomial_add_single_of_le x' P i hi, superMonomial_add_single_of_le x P i hi]
    have h1 : x' i * superMonomial x' P - x i * superMonomial x P =
        x' i * (superMonomial x' P - superMonomial x P) + (x' i - x i) * superMonomial x P := by
      rw [mul_sub, sub_mul]
      abel
    have h2 : ((P + Finsupp.single i 1 : I →₀ ℕ).degree : ℤ) = P.degree + 1 := by
      rw [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]
    rw [h1, h2]
    exact (((hx' i).mul ih).mono (by omega)).add (((hd i).mul (hdeg P)).mono (by omega))

end

end HodgeAtoms
