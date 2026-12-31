module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic

public section

universe u v

namespace HodgeAtoms

/-- The pure-algebra fold identity behind the descendant dilaton equation. For additive
endomorphisms `u i` of `X` and `v i` of `Z`, maps `w : Z → Z`, `Q : X → Z` and `S i : X → Z`
with `v i (Q x) = Q (u i x) + S i x`, `v i (S i x) = 0`, `v j (S i x) = S i (u j x)` for
`j ≠ i`, `w (S i x) = 0` and `v i (w z) = w (v i z)`, folding `v` along a list `l` starting at
`w (Q x)` equals `w` applied to `Q` applied to the fold of `u` along `l` starting at `x`. -/
theorem descendantDilatonFold
    {I : Type v} {X Z : Type u} [DecidableEq I] [AddCommGroup X] [AddCommGroup Z]
    (u : I → X →+ X) (v : I → Z →+ Z) (w : Z →+ Z) (Q : X →+ Z) (S : I → X →+ Z)
    (hv : ∀ i x, v i (Q x) = Q (u i x) + S i x)
    (hs : ∀ i x, v i (S i x) = 0)
    (hd : ∀ i j, j ≠ i → ∀ x, v j (S i x) = S i (u j x))
    (hwS : ∀ i x, w (S i x) = 0)
    (hwv : ∀ i z, v i (w z) = w (v i z)) :
    ∀ (l : List I) (x : X),
      List.foldl (fun a i => v i a) (w (Q x)) l =
        w (Q (List.foldl (fun a i => u i a) x l)) := by
  let F : (I → Z →+ Z) → List I → Z → Z :=
    fun v l y => List.foldl (fun a i => v i a) y l
  let G : (I → X →+ X) → List I → X → X :=
    fun u l y => List.foldl (fun a i => u i a) y l
  have hFzero : ∀ (l : List I), F v l 0 = 0 := by
    intro l
    induction l with
    | nil => simp only [F, List.foldl_nil]
    | cons i t ih =>
        simp only [F, List.foldl_cons]
        rw [map_zero (v i)]
        exact ih
  have hFadd : ∀ (l : List I) (y z : Z), F v l (y + z) = F v l y + F v l z := by
    intro l
    induction l with
    | nil =>
        intro y z
        simp only [F, List.foldl_nil]
    | cons i t ih =>
        intro y z
        simp only [F, List.foldl_cons]
        rw [map_add (v i)]
        exact ih (v i y) (v i z)
  have hFcomm : ∀ (l : List I) (z : Z), F v l (w z) = w (F v l z) := by
    intro l
    induction l with
    | nil =>
        intro z
        simp only [F, List.foldl_nil]
    | cons i t ih =>
        intro z
        simp only [F, List.foldl_cons]
        rw [hwv i z]
        exact ih (v i z)
  have hsec : ∀ (l : List I) (i : I) (x : X), w (F v l (S i x)) = 0 := by
    intro l
    induction l with
    | nil =>
        intro i x
        simp only [F, List.foldl_nil]
        exact hwS i x
    | cons j t ih =>
        intro i x
        simp only [F, List.foldl_cons]
        by_cases hji : j = i
        · subst hji
          rw [hs j x]
          change w (F v t (0 : Z)) = 0
          rw [hFzero t, map_zero w]
        · rw [hd i j hji x]
          exact ih i (u j x)
  have hmain : ∀ (l : List I) (x : X), w (F v l (Q x)) = w (Q (G u l x)) := by
    intro l
    induction l with
    | nil =>
        intro x
        simp only [F, G, List.foldl_nil]
    | cons i t ih =>
        intro x
        simp only [F, G, List.foldl_cons]
        rw [hv i x]
        change w (F v t (Q (u i x) + S i x)) = w (Q (G u t (u i x)))
        rw [hFadd t (Q (u i x)) (S i x), map_add w, hsec t i x, add_zero]
        exact ih (u i x)
  intro l x
  simpa only [F, G] using (hFcomm l (Q x)).trans (hmain l x)

end HodgeAtoms
