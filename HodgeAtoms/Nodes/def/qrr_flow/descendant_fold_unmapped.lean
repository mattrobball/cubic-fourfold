module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Abel

public section

universe u v

namespace HodgeAtoms

/-- The unmapped form of `descendantStringFold`: applying the fold of `v` along the `b`-powers
to `Q x` equals `Q` of the fold of `u` at `x`, plus the sum over `i` with `b i ≠ 0` of the
`S i`-correction at the fold of `u` with the `i`-th power lowered by one. -/
theorem descendantStringFold_unmapped
    {I : Type v} {X Z : Type u} [DecidableEq I] [AddCommGroup X] [AddCommGroup Z]
    (u : I → X →+ X) (v : I → Z →+ Z) (Q : X →+ Z) (S : I → X →+ Z)
    (hv : ∀ i x, v i (Q x) = Q (u i x) + S i x)
    (hs : ∀ i x, v i (S i x) = 0)
    (hd : ∀ i j, j ≠ i → ∀ x, v j (S i x) = S i (u j x)) :
    ∀ (l : List I) (_hl : l.Nodup) (b : I → ℕ) (x : X),
      List.foldl (fun a i => v i a) (Q x)
          (List.flatMap (fun i => List.replicate (b i) i) l) =
        Q (List.foldl (fun a j => u j a) x
            (List.flatMap (fun j => List.replicate (b j) j) l)) +
          ∑ i ∈ l.toFinset, if b i = 0 then 0 else
            S i (List.foldl (fun a j => u j a) x
              (List.flatMap (fun j => List.replicate (Function.update b i (b i - 1) j) j) l)) := by
  let F : (I → Z →+ Z) → List I → Z → Z :=
    fun w l y => List.foldl (fun a i => w i a) y l
  let G : (I → X →+ X) → List I → X → X :=
    fun w l y => List.foldl (fun a i => w i a) y l
  let L : (I → ℕ) → List I → List I :=
    fun b l => List.flatMap (fun i => List.replicate (b i) i) l
  let low : (I → ℕ) → I → I → ℕ :=
    fun b i j => Function.update b i (b i - 1) j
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
        simpa only [F] using ih (v i y) (v i z)
  have hcomm : ∀ (i : I) (l : List I), i ∉ l → ∀ x : X,
      F v l (S i x) = S i (G u l x) := by
    intro i l
    induction l with
    | nil =>
        intro _ x
        simp only [F, G, List.foldl_nil]
    | cons j t ih =>
        intro hmem x
        have hji : j ≠ i := by
          intro h
          exact hmem (by rw [← h]; exact List.mem_cons_self)
        have hmem' : i ∉ t := fun h => hmem (List.mem_cons_of_mem j h)
        simp only [F, G, List.foldl_cons]
        rw [hd i j hji x]
        simpa only [F, G] using ih hmem' (u j x)
  have hmemL : ∀ {b : I → ℕ} {l : List I} {i : I}, i ∈ L b l → i ∈ l := by
    intro b l i h
    simp only [L, List.mem_flatMap, List.mem_replicate] at h
    obtain ⟨j, hj, _, hij⟩ := h
    rw [hij]
    exact hj
  have hrep_append : ∀ (n : ℕ) (i : I),
      List.replicate (n + 1) i = List.replicate n i ++ [i] := by
    intro n
    induction n with
    | zero =>
        intro i
        rfl
    | succ n ihn =>
        intro i
        calc
          List.replicate ((n + 1) + 1) i = i :: List.replicate (n + 1) i := by
            rw [List.replicate_succ]
          _ = i :: (List.replicate n i ++ [i]) := by rw [ihn i]
          _ = (i :: List.replicate n i) ++ [i] := rfl
          _ = List.replicate (n + 1) i ++ [i] := by rw [List.replicate_succ]
  have hrep : ∀ (e : ℕ) (i : I) (x : X),
      F v (List.replicate (e + 1) i) (Q x) =
        Q (G u (List.replicate (e + 1) i) x) +
          S i (G u (List.replicate e i) x) := by
    intro e
    induction e with
    | zero =>
        intro i x
        simp only [F, G, List.replicate_succ, List.replicate_zero, List.foldl_cons,
          List.foldl_nil]
        exact hv i x
    | succ e ih =>
        intro i x
        have h1 := ih i x
        have hL : F v (List.replicate ((e + 1) + 1) i) (Q x) =
            v i (F v (List.replicate (e + 1) i) (Q x)) := by
          rw [hrep_append (e + 1) i]
          simp only [F, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hG : G u (List.replicate ((e + 1) + 1) i) x =
            u i (G u (List.replicate (e + 1) i) x) := by
          rw [hrep_append (e + 1) i]
          simp only [G, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hL, h1, map_add (v i), hv i (G u (List.replicate (e + 1) i) x),
          hs i (G u (List.replicate e i) x), add_zero, hG]
  have hlow_self : ∀ (b : I → ℕ) (j : I), low b j j = b j - 1 := by
    intro b j
    simpa only [low] using Function.update_self j (b j - 1) b
  have hlow_ne : ∀ (b : I → ℕ) (j k : I), k ≠ j → low b j k = b k := by
    intro b j k hkj
    simpa only [low] using Function.update_of_ne hkj (b j - 1) b
  intro l
  induction l with
  | nil =>
      intro hl b x
      simp only [List.toFinset_nil, Finset.sum_empty, List.flatMap_nil, List.foldl_nil,
        add_zero]
  | cons i t ih =>
      intro hl b x
      rw [List.nodup_cons] at hl
      obtain ⟨hi, ht⟩ := hl
      change F v (L b (i :: t)) (Q x) =
        Q (G u (L b (i :: t)) x) +
          ∑ j ∈ (i :: t).toFinset,
            if b j = 0 then 0 else S j (G u (L (low b j) (i :: t)) x)
      have ih' : ∀ (b : I → ℕ) (x : X),
          F v (L b t) (Q x) =
            Q (G u (L b t) x) +
              ∑ j ∈ t.toFinset,
                if b j = 0 then 0 else S j (G u (L (low b j) t) x) :=
        ih ht
      by_cases hbi : b i = 0
      · -- the head contributes no factor when `b i = 0`
        have hL0 : L b (i :: t) = L b t := by
          simp only [L, List.flatMap_cons, hbi, List.replicate_zero, List.nil_append]
        rw [hL0, ih' b x]
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using hi)]
        have hhead0 : (if b i = 0 then (0 : Z) else S i (G u (L (low b i) (i :: t)) x)) = 0 := by
          simp [hbi]
        rw [hhead0, zero_add]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hjt : j ∈ t := by simpa using hj
        have hji : j ≠ i := fun h => hi (h ▸ hjt)
        have hLi : L (low b j) (i :: t) = L (low b j) t := by
          have hlow_bi : low b j i = b i := hlow_ne b j i (Ne.symm hji)
          rw [show L (low b j) (i :: t) =
              List.replicate (low b j i) i ++ L (low b j) t from by
            simp only [L, List.flatMap_cons]]
          rw [hlow_bi, hbi]
          simp
        simp [hLi]
      · -- `b i = e + 1 ≠ 0`: peel the last head factor
        obtain ⟨e, hbe⟩ := Nat.exists_eq_succ_of_ne_zero hbi
        let y : X := G u (List.replicate (e + 1) i) x
        let z : X := G u (List.replicate e i) x
        have hLcons : L b (i :: t) = List.replicate (e + 1) i ++ L b t := by
          rw [show L b (i :: t) = List.replicate (b i) i ++ L b t from by
            simp only [L, List.flatMap_cons]]
          rw [hbe]
        have hLHS :
            F v (L b (i :: t)) (Q x) =
              (Q (G u (L b t) y) +
                  ∑ j ∈ t.toFinset,
                    if b j = 0 then 0 else S j (G u (L (low b j) t) y)) +
                S i (G u (L b t) z) := by
          rw [hLcons]
          have hFsplit : F v (List.replicate (e + 1) i ++ L b t) (Q x) =
              F v (L b t) (F v (List.replicate (e + 1) i) (Q x)) := by
            simp only [F, List.foldl_append]
          rw [hFsplit, hrep e i x]
          rw [hFadd (L b t) (Q y) (S i z),
            hcomm i (L b t) (fun h => hi (hmemL h)) z]
          rw [ih' b y]
        have hLlowi : L (low b i) t = L b t := by
          simp only [L]
          apply List.flatMap_congr
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [hlow_ne b i j hji]
        have hhead : G u (L (low b i) (i :: t)) x = G u (L b t) z := by
          have hself : low b i i = e := by
            rw [hlow_self b i, hbe]
            omega
          have hLi : L (low b i) (i :: t) = List.replicate e i ++ L b t := by
            rw [show L (low b i) (i :: t) =
                List.replicate (low b i i) i ++ L (low b i) t from by
              simp only [L, List.flatMap_cons]]
            rw [hself, hLlowi]
          rw [hLi]
          simp only [G, List.foldl_append]
          rfl
        have hterm : ∀ j ∈ t.toFinset,
            (if b j = 0 then 0 else S j (G u (L (low b j) (i :: t)) x)) =
              (if b j = 0 then 0 else S j (G u (L (low b j) t) y)) := by
          intro j hj
          have hjt : j ∈ t := by simpa using hj
          have hji : j ≠ i := fun h => hi (h ▸ hjt)
          have hlowi : low b j i = e + 1 := by
            rw [hlow_ne b j i (Ne.symm hji), hbe]
          have hLi : L (low b j) (i :: t) =
              List.replicate (e + 1) i ++ L (low b j) t := by
            rw [show L (low b j) (i :: t) =
                List.replicate (low b j i) i ++ L (low b j) t from by
              simp only [L, List.flatMap_cons]]
            rw [hlowi]
          have hsplit : G u (List.replicate (e + 1) i ++ L (low b j) t) x =
              G u (L (low b j) t) y := by
            simp only [G, List.foldl_append]
            rfl
          by_cases hbj : b j = 0 <;> simp [hbj, hLi, hsplit]
        have hRHS :
            Q (G u (L b (i :: t)) x) +
                (∑ j ∈ (i :: t).toFinset,
                  if b j = 0 then 0 else S j (G u (L (low b j) (i :: t)) x)) =
              (Q (G u (L b t) y) +
                  ∑ j ∈ t.toFinset,
                    if b j = 0 then 0 else S j (G u (L (low b j) t) y)) +
                S i (G u (L b t) z) := by
          have hG : G u (L b (i :: t)) x = G u (L b t) y := by
            rw [hLcons]
            simp only [G, List.foldl_append]
            rfl
          rw [hG, List.toFinset_cons, Finset.sum_insert (by simpa using hi)]
          have hif : (if b i = 0 then (0 : Z) else S i (G u (L (low b i) (i :: t)) x)) =
              S i (G u (L (low b i) (i :: t)) x) := by
            simp [hbi]
          rw [hif, hhead]
          have hsum_eq :
              (∑ j ∈ t.toFinset,
                  if b j = 0 then 0 else
                    S j (G u (L (low b j) (i :: t)) x)) =
                ∑ j ∈ t.toFinset,
                  if b j = 0 then 0 else S j (G u (L (low b j) t) y) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hterm j hj
          rw [hsum_eq]
          abel
        rw [hLHS, hRHS]

end HodgeAtoms
