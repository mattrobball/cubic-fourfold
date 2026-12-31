module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Basic.Real.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import Mathlib.Data.Finsupp.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- Bulk monomials of total degree below `cut` in finitely many directions with `λ`-order below
`cut` lie, together with their divisors, in one finite set. -/
private theorem exists_finite_low {I : Type} [Finite I] (cut : ℕ) :
    ∃ S : Set ((I ×ₗ ℕ) →₀ ℕ), S.Finite ∧ ∀ m : (I ×ₗ ℕ) →₀ ℕ,
      m.sum (fun _ a => a) < cut → (∀ j ∈ m.support, j.2 < cut) → ∀ m' ≤ m, m' ∈ S := by
  classical
  have := Fintype.ofFinite I
  let T : Finset (I ×ₗ ℕ) := (Finset.univ ×ˢ Finset.range cut).map
    (toLex (α := I × ℕ)).toEmbedding
  let B : (I ×ₗ ℕ) →₀ ℕ := ∑ j ∈ T, Finsupp.single j cut
  refine ⟨Set.Icc 0 B, Set.finite_Icc 0 B, fun m hm hj m' hm' => ⟨zero_le, hm'.trans ?_⟩⟩
  intro j
  by_cases h : j ∈ m.support
  · have hT : j ∈ T := by
      refine Finset.mem_map.mpr ⟨ofLex j, ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hj j h)⟩
    have hB : B j = cut := by
      simp [B, Finsupp.finsetSum_apply, Finsupp.single_apply, hT]
    rw [hB]
    exact (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) h).trans hm.le
  · rw [Finsupp.notMem_support_iff.mp h]
    exact Nat.zero_le _

/-- Homogeneous positive inputs of weight `w - a i - b j`, moved by `i` steps `y` of positive
energy, do not reach the exponents of energy below `cut` and the low bulk monomials once `i + j`
is large. -/
@[blueprint "fourier_positive_input_weight_cutoff"]
theorem fourierPositiveInputWeight_exists_cutoff {D I Λ : Type} [Finite I] [AddCommGroup Λ]
    (Q : AddSubmonoid Λ) (E : Λ →+ ℝ) (hE : ∀ q ∈ Q, 0 ≤ E q)
    (hfin : ∀ t : ℝ, {q : Λ | q ∈ Q ∧ E q < t}.Finite) (y : Λ) (hy : 0 < E y)
    (wt : Λ → ℤ) (coord : D → Λ) (bulk : I ×ₗ ℕ → ℤ) (degree : I → ℕ)
    (a b w : ℤ) (ha : 0 ≤ a) (hb : 0 < b) (cut : ℕ) :
    ∃ k : ℕ, ∀ i j : ℕ, k ≤ i + j →
      ∀ p : D → ((I ×ₗ ℕ) →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ),
        FourierPositiveInputWeight (fun d => wt (coord d)) bulk degree (w - a * i - b * j) p →
        (∀ d m, p d m ≠ 0 → coord d ∈ Q) →
        ∀ l : Λ, E l < cut → ∀ m : (I ×ₗ ℕ) →₀ ℕ,
          m.sum (fun _ e => e) < cut → (∀ n ∈ m.support, n.2 < cut) →
          ∀ d, ∀ m' ≤ m, l - i • y - coord d ∈ Q → p d m' = 0 := by
  classical
  obtain ⟨S, hS, hlow⟩ := exists_finite_low (I := I) cut
  let val (x : Λ × ((I ×ₗ ℕ) →₀ ℕ)) : ℤ := wt x.1 + x.2.sum (fun j e => (e : ℤ) * bulk j)
  obtain ⟨c, hc⟩ := (((hfin cut).prod hS).image val).bddBelow
  obtain ⟨n, hn⟩ := exists_nat_gt ((cut : ℝ) / E y)
  refine ⟨n + (w - c).toNat + 1, fun i j hij p hp hQ l hl m hm hm2 d m' hm' hmem => ?_⟩
  by_contra hne
  have hd := hQ d m' hne
  have h1 := hE _ hmem
  have h2 := hE _ hd
  rw [map_sub, map_sub, map_nsmul, nsmul_eq_mul] at h1
  have hi0 : 0 ≤ (i : ℝ) * E y := mul_nonneg (Nat.cast_nonneg i) hy.le
  have hi : i < n := by
    have : (i : ℝ) < n := lt_of_le_of_lt ((le_div_iff₀ hy).mpr (by linarith)) hn
    exact_mod_cast this
  have hcv : c ≤ val (coord d, m') :=
    hc ⟨(coord d, m'), ⟨⟨hd, by linarith⟩, hlow m hm hm2 m' hm'⟩, rfl⟩
  obtain ⟨⟨u, z⟩, hu⟩ := Finsupp.ne_iff.mp hne
  obtain ⟨k, hk⟩ : ∃ k, (p d m' (u, z)).coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Polynomial.ext_iff.mpr fun k => by simpa using h k)
  have hw := ((fourierPositiveInputWeight_iff _ _ _ _ _).mp hp).2 d m' u z k hk
  have hj : b * (j : ℤ) ≤ w - c := by
    have hai : 0 ≤ a * (i : ℤ) := mul_nonneg ha (Int.natCast_nonneg i)
    simp only [val] at hcv
    omega
  have hj' : (j : ℤ) ≤ w - c :=
    (le_mul_of_one_le_left (Int.natCast_nonneg j) hb).trans hj
  omega

end HodgeAtoms
