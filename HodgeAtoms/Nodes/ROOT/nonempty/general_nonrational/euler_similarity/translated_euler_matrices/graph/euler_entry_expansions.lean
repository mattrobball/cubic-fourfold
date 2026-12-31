module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.euler_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.euler_double_sum
import Mathlib.Tactic.Choose
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Subring.Basic

public section
namespace HodgeAtoms

/-- Pair an Euler entry with its translate by lifting the ambient expression through
the subring on which the translation is defined. -/
theorem novikovGraph_eulerEntry_of_expansions
    {A S R I : Type*} [Ring A] [Algebra ℂ A] [Ring S] [Algebra ℂ S] [Ring R]
    [Algebra ℂ R] [Fintype I] [DecidableEq I] {s m : ℕ}
    (G : Subalgebra ℂ (A × S)) (P : Subring R) (ψ : P →+* S)
    (ret : Fin (s + 1) ↪ I) (d : I → ℕ) (hd0 : d (ret 0) = 0)
    (hd2 : ∀ j : Fin (s + 1), 1 ≤ j.val → j.val ≤ m → d (ret j) = 2)
    (k : {j : Fin (s + 1) // m < j.val} → ℕ)
    (hk : ∀ j, d (ret j.1) = 2 * k j)
    (u : I → A) (t : Fin (s + 1) → S)
    (hu : ∀ j, (u (ret j), t j) ∈ G)
    (hz : ∀ i, i ∉ Set.range ret → (u i, 0) ∈ G)
    (x : Option {j : Fin (s + 1) // m < j.val} → R)
    (hx : ∀ v, ∃ y : P, y.val = x v ∧ ψ y = t (Option.elim' 0 Subtype.val v))
    (ha : ∀ b : ℂ, ∃ y : P, y.val = algebraMap ℂ R b ∧ ψ y = algebraMap ℂ S b)
    (g dual : I → ℂ) (c : I → I → A) (c' : I → I → R)
    (hc : ∀ i l, ∃ y : P, y.val = c' i l ∧ (c i l, ψ y) ∈ G)
    (a : A) (b : P)
    (hl : a = ∑ i, ∑ l, (algebraMap ℂ A (g i) + (1 - (d i : ℂ) / 2) • u i) *
      c i l * algebraMap ℂ A (dual l))
    (hr : b.val = ∑ i, ∑ l,
      (algebraMap ℂ R (g i) + (if i = ret 0 then x none else 0) +
        ∑ j : {j : Fin (s + 1) // m < j.val},
          if i = ret j.1 then ((1 : ℤ) - (k j : ℤ)) • x (some j) else 0) *
        c' i l * algebraMap ℂ R (dual l)) :
    (a, ψ b) ∈ G := by
  choose X hX hψX using hx
  choose C hC hψC using ha
  choose Y hY hψY using hc
  let w (i : I) : P := C (g i) + (if i = ret 0 then X none else 0) +
    ∑ j : {j : Fin (s + 1) // m < j.val},
      if i = ret j.1 then ((1 : ℤ) - (k j : ℤ)) • X (some j) else 0
  have hb : b = ∑ i, ∑ l, w i * Y i l * C (dual l) := by
    apply Subtype.ext
    refine hr.trans ?_
    change _ = P.subtype _
    have hX' : ∀ v, P.subtype (X v) = x v := hX
    have hC' : ∀ z, P.subtype (C z) = algebraMap ℂ R z := hC
    have hY' : ∀ i l, P.subtype (Y i l) = c' i l := hY
    simp only [w, map_sum, map_mul, map_add, apply_ite P.subtype, map_zero, map_zsmul,
      hX', hC', hY']
  rw [hl, hb]
  refine novikovGraph_eulerDoubleSum G ψ _ w c Y _ (fun l => C (dual l)) ?_ hψY ?_
  · intro i
    exact novikovGraph_eulerWeight G ψ ret d hd0 hd2 k hk u t hu hz X hψX
      (g i) (C (g i)) (hψC _) i
  · intro l
    rw [hψC]
    exact G.algebraMap_mem (dual l)

end HodgeAtoms
