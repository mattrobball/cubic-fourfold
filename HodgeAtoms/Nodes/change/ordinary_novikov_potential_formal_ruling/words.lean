module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR

/-- parity degree of a letter -/
def letterDeg {I : Type*} (deg : I → ℕ) (x : ℕ ×ₗ I) : ℤ := deg (ofLex x).2

/-- lower the power by one -/
def lower {I : Type*} (x : ℕ ×ₗ I) : ℕ ×ₗ I := toLex ((ofLex x).1 - 1, (ofLex x).2)

@[simp] theorem letterDeg_toLex {I : Type*} (deg : I → ℕ) (k : ℕ) (a : I) :
    letterDeg deg (toLex (k, a)) = deg a := by simp [letterDeg]

theorem ofLex_lower {I : Type*} (x : ℕ ×ₗ I) :
    ofLex (lower x) = ((ofLex x).1 - 1, (ofLex x).2) := by
  simp [lower]

theorem lower_toLex {I : Type*} (k : ℕ) (a : I) :
    lower (toLex (k, a)) = toLex (k - 1, a) := by
  simp [lower]

theorem letterDeg_lower {I : Type*} (deg : I → ℕ) (x : ℕ ×ₗ I) :
    letterDeg deg (lower x) = letterDeg deg x := by
  simp [letterDeg, ofLex_lower]

theorem toLex_zero_ofLex_second {I : Type*} (x : ℕ ×ₗ I) :
    toLex (0, (ofLex x).2) = toLex (0, (ofLex x).2) := rfl

/-- The coefficient relations for the ordinary descendant potential over a ring. -/
structure WordRelations {I B : Type*} [Fintype I] [LinearOrder I] [Ring B]
    (one : I) (deg : I → ℕ) (g D : I → I → B) (C : List (ℕ ×ₗ I) → B) : Prop where
  deg_one : deg one = 0
  central : ∀ w b, C w * b = b * C w
  central_g : ∀ a c b, g a c * b = b * g a c
  central_D : ∀ a c b, D a c * b = b * D a c
  parity_D : ∀ a c, D a c ≠ 0 → (Odd (deg a) ↔ Odd (deg c))
  symm_D : ∀ a c, D a c = (if Odd (deg a) ∧ Odd (deg c) then (-1 : ℤ) else 1) • D c a
  dual : ∀ a b, ∑ c, g b c * D a c = if a = b then 1 else 0
  symm : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
    (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) •
      C (l₁ ++ y :: x :: l₂)
  even : ∀ w, Odd ((w.map (letterDeg deg)).sum) → C w = 0
  string : ∀ w, C (toLex (0, one) :: w) =
    -(∑ r : Fin w.length, if (ofLex (w.get r)).1 = 0 then 0 else C (w.set r (lower (w.get r)))) +
    (match w with
      | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
      | _ => 0)
  dilaton : ∀ w, C (toLex (1, one) :: w) = (2 - (w.length : ℤ)) • C w
  trr : ∀ {m : ℕ} (w : Fin m → ℕ ×ₗ I) (k : ℕ) (a : I) (x y : ℕ ×ₗ I),
    C (List.ofFn w ++ [toLex (k + 1, a), x, y]) =
      -∑ S : Finset (Fin m), ((-1 : ℤ) ^ (inversionCount (letterDeg deg ∘ w) S Sᶜ +
          oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i))) *
          oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i))))) •
        ∑ e, ∑ f, C (List.ofFn (fun i => w (S.orderEmbOfFin rfl i)) ++
            [toLex (k, a), toLex (0, e)]) * D f e *
          C (List.ofFn (fun i => w (Sᶜ.orderEmbOfFin rfl i)) ++ [toLex (0, f), x, y])

/-- a point with finitely many letters, all long products zero -/
structure FinitePoint {I B : Type*} [LinearOrder I] [Ring B] (P : ZMod 2 → AddSubgroup B)
    (deg : I → ℕ) (s : Finset (ℕ ×ₗ I)) (K : ℕ) (t : ℕ ×ₗ I → B) : Prop where
  supp : ∀ x, x ∉ s → t x = 0
  mem : ∀ x, t x ∈ P (letterDeg deg x)
  nil : ∀ l : List (ℕ ×ₗ I), K ≤ l.length → (l.map t).prod = 0

/-- The exponential word series evaluated at the letter list `u`. -/
noncomputable def wordEval {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t : ℕ ×ₗ I → B) (u : List (ℕ ×ₗ I)) : B :=
  wordSeries (Λ := ↥s) (fun l => letterDeg deg l.1) K
    (fun _ w => C (List.ofFn (fun i => (w i).1) ++ u)) (fun l => t l.1)

/-- `c_x^f(t)` -/
noncomputable def lead {I B : Type*} [Fintype I] [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (D : I → I → B) (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t : ℕ ×ₗ I → B) (x : ℕ ×ₗ I) (f : I) : B :=
  ∑ b, D f b * wordEval deg C s K t [x, toLex (0, b)]

theorem wordEval_def {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t : ℕ ×ₗ I → B) (u : List (ℕ ×ₗ I)) :
    wordEval deg C s K t u =
      wordSeries (Λ := ↥s) (fun l => letterDeg deg l.1) K
        (fun _ w => C (List.ofFn (fun i => (w i).1) ++ u)) (fun l => t l.1) := by
  rfl

theorem lead_def {I B : Type*} [Fintype I] [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (D : I → I → B) (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t : ℕ ×ₗ I → B) (x : ℕ ×ₗ I) (f : I) :
    lead deg D C s K t x f = ∑ b, D f b * wordEval deg C s K t [x, toLex (0, b)] := by
  rfl

section SuperSymmetric

variable {X B : Type*} [LinearOrder X] [Ring B] (d : X → ℤ) (C : List X → B)

/-- Inserting a letter into a sorted list moves it right across the smaller letters. -/
theorem cons_orderedInsert_eq_aux
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (d x) ∧ Odd (d y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂)) (p : List X) (x : X) :
    ∀ (s : List X), s.Pairwise (· ≤ ·) →
      C (p ++ x :: s) =
        ((-1 : ℤ) ^ (s.countP fun y => decide (Odd (d x) ∧ Odd (d y) ∧ y < x))) •
          C (p ++ s.orderedInsert (· ≤ ·) x)
  | [], _ => by simp
  | y :: t, hs => by
    rw [List.pairwise_cons] at hs
    obtain ⟨hy, ht⟩ := hs
    by_cases hxy : x ≤ y
    · have hins : (y :: t).orderedInsert (· ≤ ·) x = x :: y :: t := by
        simp [List.orderedInsert_cons, hxy]
      rw [hins]
      have hcnt : (y :: t).countP
          (fun z => decide (Odd (d x) ∧ Odd (d z) ∧ z < x)) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        have hxz : x ≤ z := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hxy
          · exact hxy.trans (hy z hz)
        simp [not_lt.mpr hxz]
      rw [hcnt]
      simp
    · have hlt : y < x := not_le.mp hxy
      have hins : (y :: t).orderedInsert (· ≤ ·) x = y :: t.orderedInsert (· ≤ ·) x := by
        simp [List.orderedInsert_cons, hxy]
      rw [hins, hsym p x y t]
      have h2 : p ++ y :: x :: t = (p ++ [y]) ++ x :: t := by simp
      rw [h2, cons_orderedInsert_eq_aux hsym (p ++ [y]) x t ht]
      have h3 : (p ++ [y]) ++ t.orderedInsert (· ≤ ·) x =
          p ++ y :: t.orderedInsert (· ≤ ·) x := by simp
      rw [h3, smul_smul, List.countP_cons]
      congr 1
      have hp : (decide (Odd (d x) ∧ Odd (d y) ∧ y < x) : Bool) =
          decide (Odd (d x) ∧ Odd (d y)) := by
        simp [hlt]
      rw [hp]
      by_cases h : Odd (d x) ∧ Odd (d y)
      · simp [h, pow_succ]
      · simp [h]

/-- Sorting a list by the letter order multiplies `C` by the Koszul sign. -/
theorem C_ofFn_eq_sorted
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (d x) ∧ Odd (d y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂)) :
    ∀ {m : ℕ} (p : List X) (ℓ : Fin m → X),
      C (p ++ List.ofFn ℓ) =
        bulkKoszulSign d ℓ • C (p ++ (List.ofFn ℓ).insertionSort (· ≤ ·))
  | 0, p, ℓ => by
    simp [bulkKoszulSign]
  | m + 1, p, ℓ => by
    rw [List.ofFn_succ]
    have h1 : p ++ ℓ 0 :: List.ofFn (fun i : Fin m => ℓ i.succ) =
        (p ++ [ℓ 0]) ++ List.ofFn (fun i : Fin m => ℓ i.succ) := by simp
    rw [h1, C_ofFn_eq_sorted hsym (p ++ [ℓ 0]) (fun i : Fin m => ℓ i.succ)]
    have h2 : (p ++ [ℓ 0]) ++ (List.ofFn fun i : Fin m => ℓ i.succ).insertionSort (· ≤ ·) =
        p ++ ℓ 0 :: (List.ofFn fun i : Fin m => ℓ i.succ).insertionSort (· ≤ ·) := by simp
    rw [h2]
    have hins := cons_orderedInsert_eq_aux (C := C) (d := d) hsym p (ℓ 0)
      ((List.ofFn fun i : Fin m => ℓ i.succ).insertionSort (· ≤ ·))
      (List.pairwise_insertionSort _ _)
    rw [hins, smul_smul, List.insertionSort_cons]
    congr 1
    have hperm : List.Perm ((List.ofFn fun i : Fin m => ℓ i.succ).insertionSort (· ≤ ·))
        (List.ofFn fun i : Fin m => ℓ i.succ) := List.perm_insertionSort _ _
    have hcnt := hperm.countP_eq (p := fun y => decide (Odd (d (ℓ 0)) ∧ Odd (d y) ∧ y < ℓ 0))
    rw [bulkKoszulSign_succ d ℓ]
    change bulkKoszulSign d (fun i : Fin m => ℓ i.succ) *
        (-1 : ℤ) ^ (((List.ofFn fun i : Fin m => ℓ i.succ).insertionSort (· ≤ ·)).countP
          fun y => decide (Odd (d (ℓ 0)) ∧ Odd (d y) ∧ y < ℓ 0)) =
      (-1 : ℤ) ^ (((List.ofFn fun i : Fin m => ℓ i.succ).countP
          fun y => decide (Odd (d (ℓ 0)) ∧ Odd (d y) ∧ y < ℓ 0))) *
        bulkKoszulSign d (fun i : Fin m => ℓ i.succ)
    rw [hcnt]
    ring

/-- Permuting the positions of a word changes `C` of the word by the Koszul sign of the
permutation. -/
theorem C_ofFn_perm
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (d x) ∧ Odd (d y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂))
    (u₀ : List X) {m : ℕ} (w : Fin m → X) (σ : Equiv.Perm (Fin m)) :
    C (List.ofFn (w ∘ σ) ++ u₀) =
      bulkKoszulSign (fun i => d (w i)) σ • C (List.ofFn w ++ u₀) := by
  classical
  let Cw : List (Fin m) → B := fun L => C (L.map w ++ u₀)
  have hsymw : ∀ l₁ x y l₂, Cw (l₁ ++ x :: y :: l₂) =
      (if Odd ((fun i : Fin m => d (w i)) x) ∧ Odd ((fun i : Fin m => d (w i)) y)
        then (-1 : ℤ) else 1) • Cw (l₁ ++ y :: x :: l₂) := by
    intro l₁ x y l₂
    have h1 : Cw (l₁ ++ x :: y :: l₂) =
        C (l₁.map w ++ w x :: w y :: (l₂.map w ++ u₀)) := by
      simp [Cw, List.append_assoc]
    have h2 : Cw (l₁ ++ y :: x :: l₂) =
        C (l₁.map w ++ w y :: w x :: (l₂.map w ++ u₀)) := by
      simp [Cw, List.append_assoc]
    rw [h1, h2]
    exact hsym (l₁.map w) (w x) (w y) (l₂.map w ++ u₀)
  let h : Fin m → ℤ := fun i => d (w i)
  have hsort := C_ofFn_eq_sorted (d := h) (C := Cw) hsymw ([] : List (Fin m)) (σ : Fin m → Fin m)
  have hfin : (List.ofFn (σ : Fin m → Fin m)).insertionSort (· ≤ ·) = List.finRange m := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort _ _)
      (List.pairwise_le_finRange m) ?_
    refine (List.perm_insertionSort _ _).trans ?_
    simpa [List.ofFn_id] using Equiv.Perm.ofFn_comp_perm σ (id : Fin m → Fin m)
  have hleft : Cw (List.ofFn (σ : Fin m → Fin m)) = C (List.ofFn (w ∘ σ) ++ u₀) := by
    simp only [Cw]
    congr 1
    simp [List.ofFn_eq_map, List.map_map]
  have hright : Cw (List.finRange m) = C (List.ofFn w ++ u₀) := by
    simp only [Cw]
    congr 1
    rw [List.ofFn_eq_map]
  simp only [List.nil_append] at hsort
  rw [hleft, hfin, hright] at hsort
  simpa [h] using hsort

end SuperSymmetric

/-- The evaluation `C (ofFn w ++ u)` satisfies the super-symmetry condition in the word positions. -/
theorem isSuperSymmetric_ofFn {X B Λ : Type*} [LinearOrder X] [Ring B]
    (d : X → ℤ) (C : List X → B)
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (d x) ∧ Odd (d y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂))
    (val : Λ → X) (u : List X) {m : ℕ} :
    IsSuperSymmetric (Λ := Λ) (fun l => d (val l))
      (fun w : Fin m → Λ => C (List.ofFn (fun i => val (w i)) ++ u)) := by
  refine (QRR.isSuperSymmetric_iff _ _).mpr ?_
  intro σ w
  simpa [Function.comp_def] using
    (C_ofFn_perm (d := d) (C := C) hsym u (fun i => val (w i)) σ)

section MoveLetters

variable {X B : Type*} [Ring B] (d : X → ℤ) (C : List X → B)

/-- Moving a letter right across a list multiplies `C` by the Koszul sign of the letters passed. -/
theorem C_append_cons_mul
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (d x) ∧ Odd (d y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂)) (x : X) (Q : List X) :
    ∀ (p L : List X), C (p ++ x :: L ++ Q) =
      ((-1 : ℤ) ^ (L.countP fun y => decide (Odd (d x) ∧ Odd (d y)))) •
        C (p ++ L ++ x :: Q)
  | p, [] => by simp
  | p, y :: t => by
    have h1 : p ++ x :: (y :: t) ++ Q = p ++ x :: y :: (t ++ Q) := by simp
    have h2 : p ++ y :: x :: (t ++ Q) = (p ++ [y]) ++ x :: t ++ Q := by simp
    rw [h1, hsym p x y (t ++ Q), h2, C_append_cons_mul hsym x Q (p ++ [y]) t]
    have h3 : (p ++ [y]) ++ t ++ x :: Q = p ++ y :: t ++ x :: Q := by simp
    rw [h3, smul_smul, List.countP_cons]
    congr 1
    by_cases h : Odd (d x) ∧ Odd (d y)
    · simp [h, pow_succ]
    · simp [h]

/-- Moving an even letter from after a prefix to its front does not change `C`. -/
theorem C_append_even_cons
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (d x) ∧ Odd (d y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂)) {y : X} (hy : ¬ Odd (d y)) :
    ∀ (l₁ l₂ : List X), C (l₁ ++ y :: l₂) = C (y :: l₁ ++ l₂) := by
  intro l₁ l₂
  have h := C_append_cons_mul (d := d) (C := C) hsym y l₂ [] l₁
  simp only [List.nil_append] at h
  have hp : (l₁.countP fun z => decide (Odd (d y) ∧ Odd (d z))) = 0 := by
    rw [List.countP_eq_zero]
    intro z _
    simp [hy]
  rw [hp] at h
  simpa using h.symm

/-- Swapping the first two letters of the evaluation `wordEval`. -/
theorem wordEval_cons_swap {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B)
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂))
    (s : Finset (ℕ ×ₗ I)) (K : ℕ) (t : ℕ ×ₗ I → B) (p q : ℕ ×ₗ I)
    (rest : List (ℕ ×ₗ I)) :
    wordEval deg C s K t (p :: q :: rest) =
      (if Odd (letterDeg deg p) ∧ Odd (letterDeg deg q) then (-1 : ℤ) else 1) •
        wordEval deg C s K t (q :: p :: rest) := by
  rw [wordEval_def, wordEval_def]
  simp_rw [wordSeries_def, wordSum_def]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsum : (∑ w : Fin m → ↥s,
        wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) *
          C (List.ofFn (fun i => (w i).1) ++ (p :: q :: rest))) =
      (if Odd (letterDeg deg p) ∧ Odd (letterDeg deg q) then (-1 : ℤ) else 1) •
        (∑ w : Fin m → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            C (List.ofFn (fun i => (w i).1) ++ (q :: p :: rest))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := hsym (List.ofFn (fun i => (w i).1)) p q rest
    rw [h, mul_smul_comm]
  rw [hsum]
  exact smul_comm _ _ _

end MoveLetters

section WordSeriesInsert

variable {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]

/-- Inserting a vector into the exponential word series is multiplication by the corresponding
shifted word evaluation. -/
theorem wordSeriesInsert_eq_wordEval
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B)
    (hsym : ∀ l₁ x y l₂, C (l₁ ++ x :: y :: l₂) =
      (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) •
        C (l₁ ++ y :: x :: l₂))
    (s : Finset (ℕ ×ₗ I)) (K : ℕ) (t v : ℕ ×ₗ I → B) (u : List (ℕ ×ₗ I)) :
    wordSeriesInsert (Λ := ↥s) (fun l => letterDeg deg l.1) K
        (fun _ w => C (List.ofFn (fun i => (w i).1) ++ u))
        (fun l => t l.1) (fun l => v l.1)
      = ∑ x ∈ s, v x * wordEval deg C s K t (x :: u) := by
  classical
  have hinner : ∀ (m : ℕ) (l : ↥s) (w : Fin m → ↥s),
      (if Odd ((fun l : ↥s => letterDeg deg l.1) l)
          then (-1 : ℤ) ^ oddCount ((fun l : ↥s => letterDeg deg l.1) ∘ w) else 1) •
          ((fun l : ↥s => v l.1) l *
            wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w)) *
          C (List.ofFn (fun i : Fin (m + 1) => ((Fin.cons l w : Fin (m + 1) → ↥s) i).1) ++ u)
        = v l.1 * (wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
          C (List.ofFn (fun i => (w i).1) ++ l.1 :: u)) := by
    intro m l w
    have hlist : List.ofFn (fun i : Fin (m + 1) =>
          ((Fin.cons l w : Fin (m + 1) → ↥s) i).1) =
        l.1 :: List.ofFn (fun i => (w i).1) := by
      rw [List.ofFn_succ]
      simp [Fin.cons_zero, Fin.cons_succ]
    have hmove := C_append_cons_mul (d := letterDeg deg) (C := C) hsym l.1 u [] (List.ofFn (fun i => (w i).1))
    simp only [List.nil_append] at hmove
    have hcnt : (List.ofFn (fun i => (w i).1)).countP
        (fun y => decide (Odd (letterDeg deg l.1) ∧ Odd (letterDeg deg y))) =
        if Odd (letterDeg deg l.1)
          then oddCount ((fun l : ↥s => letterDeg deg l.1) ∘ w) else 0 := by
      rw [HodgeAtoms.countP_ofFn_eq_sum]
      by_cases hl : Odd (letterDeg deg l.1)
      · rw [if_pos hl]
        rw [oddCount_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hl]
      · rw [if_neg hl]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hl]
    have hsign : (-1 : ℤ) ^ (List.ofFn (fun i => (w i).1)).countP
          (fun y => decide (Odd (letterDeg deg l.1) ∧ Odd (letterDeg deg y))) =
        (if Odd (letterDeg deg l.1)
          then (-1 : ℤ) ^ oddCount ((fun l : ↥s => letterDeg deg l.1) ∘ w) else 1) := by
      rw [hcnt]
      split_ifs <;> simp
    rw [hlist]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hmove]
    have hsq : ((-1 : ℤ) ^ (List.ofFn (fun i => (w i).1)).countP
          (fun y => decide (Odd (letterDeg deg l.1) ∧ Odd (letterDeg deg y)))) *
        ((-1 : ℤ) ^ (List.ofFn (fun i => (w i).1)).countP
          (fun y => decide (Odd (letterDeg deg l.1) ∧ Odd (letterDeg deg y)))) = 1 := by
      rw [← mul_pow]; simp
    rw [← hsign, smul_mul_smul_comm, hsq, one_smul, mul_assoc]
  have hterm : ∀ m : ℕ,
      wordSumInsert (Λ := ↥s) (fun l => letterDeg deg l.1) m
        (fun w => C (List.ofFn (fun i => (w i).1) ++ u))
        (fun l => t l.1) (fun l => v l.1)
      = ∑ l : ↥s, v l.1 * wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) m
          (fun w => C (List.ofFn (fun i => (w i).1) ++ l.1 :: u))
          (fun l => t l.1) := by
    intro m
    rw [wordSumInsert_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [wordSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact hinner m l w
  rw [wordSeriesInsert_def]
  simp only [hterm]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_subtype (p := fun x => x ∈ s) s (fun x => Iff.rfl)
    (fun x => ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
      (v x * wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) m
        (fun w => C (List.ofFn (fun i => (w i).1) ++ x :: u))
        (fun l => t l.1)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wordEval_def, wordSeries_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm]

end WordSeriesInsert

/-- Inserting `t` itself as the inserted vector gives the next word sum. -/
theorem wordSumInsert_self_eq_wordSum {Λ S : Type*} [Fintype Λ] [Ring S] [Algebra ℂ S]
    (dg : Λ → ℤ) (m : ℕ) (f : (Fin (m + 1) → Λ) → S) (t : Λ → S) :
    wordSumInsert dg m f t t = wordSum dg (m + 1) f t := by
  rw [wordSumInsert_def, wordSum_def, ← Fintype.sum_prod_type',
    ← (Fin.consEquiv fun _ : Fin (m + 1) => Λ).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (Fin.consEquiv fun _ : Fin (m + 1) => Λ) p =
      (Fin.cons p.1 p.2 : Fin (m + 1) → Λ) := rfl
  rw [h1]
  simp [Fin.comp_cons]

section WordEvalMono

variable {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]

/-- Enlarging the finite set of letters does not change the word evaluation. -/
theorem wordEval_mono (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B)
    {s s' : Finset (ℕ ×ₗ I)} (hs : s ⊆ s') (K : ℕ) {t : ℕ ×ₗ I → B}
    (hsupp : ∀ x, x ∉ s → t x = 0) (u : List (ℕ ×ₗ I)) :
    wordEval deg C s K t u = wordEval deg C s' K t u := by
  classical
  rw [wordEval_def, wordEval_def]
  simp only [wordSeries_def, wordSum_def]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  let emb : (Fin m → ↥s) → (Fin m → ↥s') := fun w i => ⟨(w i).1, hs (w i).2⟩
  have hemb : Function.Injective emb := by
    intro a b hab
    funext i
    apply Subtype.ext
    exact congrArg (fun f => (f i).1) hab
  refine Fintype.sum_of_injective emb hemb
    (fun w => wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
        ((fun l : ↥s => t l.1) ∘ w) *
      C (List.ofFn (fun i => (w i).1) ++ u))
    (fun w' => wordProd ((fun l : ↥s' => letterDeg deg l.1) ∘ w')
        ((fun l : ↥s' => t l.1) ∘ w') *
      C (List.ofFn (fun i => (w' i).1) ++ u)) ?_ ?_
  · intro w' hw'
    by_contra hne
    apply hw'
    have hall : ∀ i, (w' i).1 ∈ s := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := h
      have hti : t ((w' i).1) = 0 := hsupp _ hi
      have hmem : (0 : B) ∈ List.ofFn (fun j : Fin m => t ((w' j).1)) := by
        rw [List.mem_ofFn]
        exact ⟨i, hti⟩
      have hprod : (List.ofFn (fun j : Fin m => t ((w' j).1))).prod = 0 :=
        List.prod_eq_zero hmem
      have hwp : wordProd ((fun l : ↥s' => letterDeg deg l.1) ∘ w')
          ((fun l : ↥s' => t l.1) ∘ w') = 0 := by
        rw [wordProd_def]
        have hcongr : (List.ofFn fun j : Fin m => ((fun l : ↥s' => t l.1) ∘ w') j) =
            List.ofFn (fun j : Fin m => t ((w' j).1)) := rfl
        rw [hcongr, hprod, smul_zero]
      exact hne (by rw [hwp, zero_mul])
    let w : Fin m → ↥s := fun i => ⟨(w' i).1, hall i⟩
    refine ⟨w, ?_⟩
    funext i
    apply Subtype.ext
    rfl
  · intro w
    rfl

end WordEvalMono

section SuperCommute

variable {X S : Type*} [Ring S] [Algebra ℂ S] {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P)

include hP in
/-- A product of parity-homogeneous factors lies in the sum parity. -/
theorem list_prod_mem_parity (val : X → S) (dgx : X → ℤ)
    (hval : ∀ x, val x ∈ P (dgx x)) (L : List X) :
    (L.map val).prod ∈ P ((L.map dgx).sum) := by
  induction L with
  | nil => simpa using hP.one_mem
  | cons x t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h := hP.mul_mem (dgx x : ℤ) ((List.map dgx t).sum) (val x)
      (List.map val t).prod (hval x) ih
    simpa using h

include hP in
/-- Moving a parity-homogeneous element past a word product. -/
theorem mul_wordProd_eq {Λ : Type*} [Fintype Λ] {dg : Λ → ℤ} (t : Λ → S)
    (ht : ∀ l, t l ∈ P (dg l)) (x : S) {a : ℤ} (hx : x ∈ P a) {m : ℕ}
    (w : Fin m → Λ) :
    x * wordProd (dg ∘ w) (t ∘ w) =
      (if Odd a ∧ Odd ((List.ofFn (dg ∘ w)).sum) then (-1 : ℤ) else 1) •
        (wordProd (dg ∘ w) (t ∘ w) * x) := by
  have hmem : (List.ofFn fun i : Fin m => t (w i)).prod ∈
      P ((List.ofFn fun i : Fin m => dg (w i)).sum) := by
    have h := list_prod_mem_parity hP (fun i : Fin m => t (w i))
      (fun i : Fin m => dg (w i)) (fun i => ht (w i)) (List.finRange m)
    simpa [List.ofFn_eq_map] using h
  have hcomm := (superCommute_iff a ((List.ofFn fun i : Fin m => dg (w i)).sum) x
    (List.ofFn fun i : Fin m => t (w i)).prod).mp
    (hP.comm a ((List.ofFn fun i : Fin m => dg (w i)).sum) x
      (List.ofFn fun i : Fin m => t (w i)).prod hx hmem)
  have ht_eq : (fun i : Fin m => (t ∘ w) i) = fun i : Fin m => t (w i) := rfl
  have hdg_eq : (fun i : Fin m => (dg ∘ w) i) = fun i : Fin m => dg (w i) := rfl
  simp only [wordProd_def, ht_eq, hdg_eq]
  rw [mul_smul_comm, hcomm, smul_mul_assoc, smul_smul, smul_smul, mul_comm]

include hP in
/-- Commuting a parity-homogeneous element past `wordEval`. -/
theorem wordEval_mul_eq {I : Type*} [LinearOrder I]
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → S)
    (hcentral : ∀ w b, C w * b = b * C w)
    (heven : ∀ w, Odd ((w.map (letterDeg deg)).sum) → C w = 0)
    (s : Finset (ℕ ×ₗ I)) (K : ℕ) {t : ℕ ×ₗ I → S}
    (ht : ∀ x, t x ∈ P (letterDeg deg x))
    (u : List (ℕ ×ₗ I)) (x : S) (a : ℤ) (hx : x ∈ P a) :
    x * wordEval deg C s K t u =
      (if Odd a ∧ Odd ((u.map (letterDeg deg)).sum) then (-1 : ℤ) else 1) •
        (wordEval deg C s K t u * x) := by
  classical
  simp only [wordEval_def, wordSeries_def, wordSum_def]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hS : x * (∑ w : Fin m → ↥s,
        wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) *
          C (List.ofFn (fun i => (w i).1) ++ u)) =
      (if Odd a ∧ Odd ((u.map (letterDeg deg)).sum) then (-1 : ℤ) else 1) •
        ((∑ w : Fin m → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            C (List.ofFn (fun i => (w i).1) ++ u)) * x) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    set wp := wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
      ((fun l : ↥s => t l.1) ∘ w) with hwp
    set pW := (List.ofFn fun i : Fin m => letterDeg deg (w i).1).sum with hpW
    set z := List.ofFn (fun i : Fin m => (w i).1) ++ u with hz
    have hsum_z : (z.map (letterDeg deg)).sum = pW + (u.map (letterDeg deg)).sum := by
      simp [hz, List.map_append, hpW]
      rfl
    by_cases hodd : Odd (pW + (u.map (letterDeg deg)).sum)
    · have hCz : C z = 0 := heven z (by rw [hsum_z]; exact hodd)
      simp [wp, z, hCz]
    · have hpar : Odd pW ↔ Odd ((u.map (letterDeg deg)).sum) := by
        constructor
        · intro hw
          by_contra hu
          have he := Int.not_odd_iff_even.mp hu
          exact hodd (Odd.add_even hw he)
        · intro hu
          by_contra hw
          have he := Int.not_odd_iff_even.mp hw
          exact hodd (by rw [add_comm]; exact Odd.add_even hu he)
      have hsign_eq :
          (if Odd a ∧ Odd pW then (-1 : ℤ) else 1) =
            (if Odd a ∧ Odd ((u.map (letterDeg deg)).sum) then (-1 : ℤ) else 1) := by
        by_cases ha : Odd a
        · have h1 : Odd pW = Odd ((u.map (letterDeg deg)).sum) := propext hpar
          simp [ha, h1]
        · simp [ha]
      have hwp_eq := mul_wordProd_eq (P := P) hP
        (dg := fun l : ↥s => letterDeg deg l.1) (t := fun l : ↥s => t l.1)
        (fun l => ht l.1) x hx w
      have hwp_eq' : x * wp =
          (if Odd a ∧ Odd pW then (-1 : ℤ) else 1) • (wp * x) := by
        simpa [wp, pW, Function.comp_def] using hwp_eq
      calc x * (wp * C z)
          = (x * wp) * C z := by rw [mul_assoc]
        _ = ((if Odd a ∧ Odd pW then (-1 : ℤ) else 1) • (wp * x)) * C z := by
              rw [hwp_eq']
        _ = (if Odd a ∧ Odd pW then (-1 : ℤ) else 1) • ((wp * x) * C z) := by
              rw [smul_mul_assoc]
        _ = (if Odd a ∧ Odd pW then (-1 : ℤ) else 1) • (wp * (x * C z)) := by
              rw [mul_assoc]
        _ = (if Odd a ∧ Odd pW then (-1 : ℤ) else 1) • (wp * (C z * x)) := by
              rw [← hcentral z x]
        _ = (if Odd a ∧ Odd pW then (-1 : ℤ) else 1) • ((wp * C z) * x) := by
              rw [← mul_assoc]
        _ = (if Odd a ∧ Odd ((u.map (letterDeg deg)).sum) then (-1 : ℤ) else 1) •
              ((wp * C z) * x) := by rw [hsign_eq]
  rw [mul_smul_comm, hS, smul_mul_assoc]
  exact smul_comm _ _ _

end SuperCommute

end HodgeAtoms.FormalRuling
