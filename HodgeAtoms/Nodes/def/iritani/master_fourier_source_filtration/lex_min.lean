module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finite.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Int.LeastGreatest

public section

namespace HodgeAtoms

/-- A family indexed by triples `(l, k, m)`, with `k` an integer, whose support lies over a set of
pairs `(l, m)` with finitely many elements below each value of `φ`, and with `k` bounded below for
each pair, has a smallest support index for the order by `φ (l, m)` first and by `k` second. -/
@[blueprint "exists_lex_min_support_index"]
theorem exists_lexMin_supportIndex {Λ M W : Type} [Zero W] (φ : Λ × M → ℝ) (s : Set (Λ × M))
    (hfin : ∀ B : ℝ, {p | p ∈ s ∧ φ p ≤ B}.Finite) (v : Λ × ℤ → M → W)
    (hs : ∀ l m, v l m ≠ 0 → (l.1, m) ∈ s)
    (hlow : ∀ l m, ∃ low : ℤ, ∀ k < low, v (l, k) m = 0) (l : Λ × ℤ) (m : M) (hl : v l m ≠ 0) :
    ∃ l₀ m₀, v l₀ m₀ ≠ 0 ∧ ∀ l' m', v l' m' ≠ 0 →
      toLex (φ (l₀.1, m₀), l₀.2) ≤ toLex (φ (l'.1, m'), l'.2) := by
  have hf : {p : Λ × M | (∃ k, v (p.1, k) p.2 ≠ 0) ∧ φ p ≤ φ (l.1, m)}.Finite :=
    (hfin (φ (l.1, m))).subset fun p hp => ⟨by
      obtain ⟨k, hk⟩ := hp.1
      exact hs (p.1, k) p.2 hk, hp.2⟩
  -- the least `k` over a pair in the support
  have hk : ∀ p : Λ × M, (∃ k, v (p.1, k) p.2 ≠ 0) →
      ∃ k, v (p.1, k) p.2 ≠ 0 ∧ ∀ k', v (p.1, k') p.2 ≠ 0 → k ≤ k' := by
    intro p hp
    obtain ⟨low, hlo⟩ := hlow p.1 p.2
    obtain ⟨k, h1, h2⟩ := Int.exists_least_of_bdd (P := fun k => v (p.1, k) p.2 ≠ 0)
      ⟨low, fun z hz => not_lt.mp fun h => hz (hlo z h)⟩ hp
    exact ⟨k, h1, h2⟩
  classical
  let κ : Λ × M → ℤ := fun p => if h : ∃ k, v (p.1, k) p.2 ≠ 0 then (hk p h).choose else 0
  have hκ : ∀ p (h : ∃ k, v (p.1, k) p.2 ≠ 0), v (p.1, κ p) p.2 ≠ 0 ∧
      ∀ k', v (p.1, k') p.2 ≠ 0 → κ p ≤ k' := by
    intro p h
    have : κ p = (hk p h).choose := dif_pos h
    rw [this]
    exact (hk p h).choose_spec
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (fun p => toLex (φ p, κ p)) hf
    ⟨(l.1, m), ⟨⟨l.2, hl⟩, le_rfl⟩⟩
  refine ⟨(p.1, κ p), p.2, (hκ p hp.1).1, fun l' m' h' => ?_⟩
  have hex : ∃ k, v ((l'.1, m').1, k) (l'.1, m').2 ≠ 0 := ⟨l'.2, h'⟩
  by_cases hle : φ (l'.1, m') ≤ φ (l.1, m)
  · refine (hmin (l'.1, m') ⟨hex, hle⟩).trans ?_
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, (hκ _ hex).2 _ h'⟩)
  · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (lt_of_le_of_lt hp.2 (not_le.mp hle)))

end HodgeAtoms
