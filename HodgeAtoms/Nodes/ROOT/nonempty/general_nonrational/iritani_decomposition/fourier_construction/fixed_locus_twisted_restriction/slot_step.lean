module

public import TauCeti.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Hom.Defs

public section
namespace HodgeAtoms

/-- A binary identity at an interior slot extends to ordered words as
long as the other slots lift simultaneously to the common test ring. -/
theorem bigJFixed_slot_step {H D R : Type} [Ring H] [Ring D] [Ring R]
    {I V : Type*} [Fintype I] [AddCommMonoid V] {s : ℕ} (j : Fin s)
    (F : R →+* H) (G : R →+* D)
    (w : Fin s → H) (v : I → Fin s → D)
    (A : H) (B : I → D) (ev : H → V) (tail : I → D → V)
    (ha : w j = A) (hb : ∀ i, v i j = B i)
    (hlift : ∀ l, l ≠ j → ∃ z, w l = F z ∧ ∀ i, v i l = G z)
    (diag : ∀ p q, ev (F p * A * F q) = ∑ i, tail i (G p * B i * G q)) :
    ev (List.ofFn w).prod = ∑ i, tail i (List.ofFn (v i)).prod := by
  classical
  choose! z hz hv using hlift
  let p := ((List.ofFn z).take j.val).prod
  let q := ((List.ofFn z).drop (j.val + 1)).prod
  have split {M : Type} [Ring M] (f : R →+* M) (u : Fin s → M) (x : M)
      (hx : u j = x) (hu : ∀ l, l ≠ j → u l = f (z l)) :
      (List.ofFn u).prod = f p * x * f q := by
    have he : u = Function.update (f ∘ z) j x := by
      ext l
      by_cases h : l = j
      · subst l
        rw [Function.update_self, hx]
      · rw [Function.update_of_ne h, hu l h]
        rfl
    unfold p q
    rw [he, List.ofFn_update, ← List.map_ofFn, List.prod_append, List.prod_cons,
      map_list_prod, map_list_prod, List.map_take, List.map_drop, mul_assoc]
  rw [split F w A ha hz, diag]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (tail i) (split G (v i) (B i) (hb i) (fun l h => hv l h i)).symm

end HodgeAtoms
