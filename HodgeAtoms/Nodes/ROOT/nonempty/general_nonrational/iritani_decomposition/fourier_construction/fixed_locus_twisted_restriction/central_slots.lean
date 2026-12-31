module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Action.Defs
public section
namespace HodgeAtoms
open scoped Classical

/-- Move central insertions through the ordered test to their designated slots. -/
theorem bigJFixed_central_slots {A B X Y ι : Type*} [Monoid A] [Monoid B] [MulAction B X]
    {n : ℕ} (u : ι ↪ Fin n) (e : Fin n → A) (E : ι → B) (P : X → Prop)
    (test : X → A → Y) (hc : ∀ i a, Commute (e i) a)
    (h : ∀ j x, P x → P (E j • x) ∧ ∀ a, test (E j • x) a = test x (a * e (u j)))
    (l : List ι) (hl : l.Nodup) (x : X) (hx : P x) (p : Fin n → A) :
    test ((l.map E).prod • x) (List.ofFn p).prod =
      test x (List.ofFn fun i => if i ∈ l.map u then e i * p i else p i).prod := by
  have slot {m : ℕ} (q : Fin m → A) (j : Fin m) (a : A) (ha : ∀ b, Commute a b) :
      (List.ofFn q).prod * a =
        (List.ofFn fun i => if i = j then a * q i else q i).prod := by
    induction m with
    | zero => exact Fin.elim0 j
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.succ_ne_zero, ↓reduceIte]
        rw [← (ha _).eq, mul_assoc]
      | succ j =>
        simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, Fin.succ_inj]
        rw [mul_assoc, ih (fun i => q i.succ) j]
  have closed (s : List ι) : P ((s.map E).prod • x) := by
    induction s with
    | nil => simpa using hx
    | cons j s ih => simpa only [List.map_cons, List.prod_cons, mul_smul] using (h j _ ih).1
  induction l generalizing p with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, mul_smul, (h j _ (closed l)).2, slot p (u j) _ (hc _), ih hl]
    congr 3
    funext i
    by_cases hi : i = u j
    · subst i
      simp [EmbeddingLike.apply_eq_iff_eq, hj]
    · simp [hi]
end HodgeAtoms
