module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.FinRange

public section

set_option quotPrecheck false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

/-- An ordered product of commuting factors which are trivial outside the image of `u` can be
taken in the order given by `u`. -/
theorem bigJFixed_prod_reorder {R : Type*} [Monoid R] {q m : ℕ} (u : Fin q ↪ Fin m)
    (f : Fin m → R) (h : ∀ i ∉ Set.range u, f i = 1) (hc : ∀ i j, Commute (f (u i)) (f (u j))) :
    (List.ofFn f).prod = (List.ofFn fun j => f (u j)).prod := by
  classical
  have drop (l : List (Fin m)) :
      (l.map f).prod = ((l.filter fun i => decide (i ∈ Set.range u)).map f).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases a : i ∈ Set.range u
      · rw [List.filter_cons_of_pos (by simpa using a), List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using a), List.map_cons, List.prod_cons, h i a,
          one_mul, ih]
  have perm : List.Perm ((List.finRange m).filter (fun i => decide (i ∈ Set.range u)))
      ((List.finRange q).map u) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _)
      ((List.nodup_finRange q).map u.injective)).mpr fun i => ?_
    simp
  rw [List.ofFn_eq_map, List.ofFn_eq_map, drop]
  refine ((perm.map f).prod_eq' ?_).trans (by rw [List.map_map]; rfl)
  refine List.Pairwise.map f (R := fun a b => Commute (f a) (f b)) (fun _ _ h => h) ?_
  refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
  intro a b ha hb _
  obtain ⟨i, rfl⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
  obtain ⟨j, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
  exact hc i j

variable {k : Type} [Field k] {r : ℕ}
local notation "Quo[" F "]" =>
  stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) (F).stack (F).action
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators r))
  (LocalizedEquivariantChow X)

/-- The node caps and the smoothing caps of the occupied slots, with the identity at every other
slot, can be multiplied in the order in which the slots are cut. -/
theorem bigJFixed_ordered_caps (X : AffineEquivariantDMStack k r) {q m : ℕ} (u : Fin q ↪ Fin m)
    (V : Fin (m + 1) → StackFiniteLocallyFreeModule (Quo[X]).X)
    (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) (e : Fin m → ℕ)
    (w : Fin m → (EndCap[X])ˣ)
    (hv : ∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1)
    (hu : ∀ j x, ∀ t : x.base, ((U (u j)).pullback x).rank t = 1)
    (hr : ∀ j x, ∀ t : x.base, ((R (u j)).pullback x).rank t = e (u j))
    (he : ∀ j, (w (u j) : EndCap[X]) = localizedEquivariantChernCap X (U (u j)) 1) :
    (List.ofFn fun i => if i ∈ (Finset.univ.map u)ᶜ then (1 : EndCap[X]) else
      localizedEquivariantChernCap X (R i) (e i)).prod =
      (List.ofFn fun j => localizedEquivariantChernCap X (R (u j)) (e (u j))).prod ∧
    (List.ofFn fun i => if i ∈ (Finset.univ.map u)ᶜ then (1 : EndCap[X]) else
      -localizedEquivariantChernCap X (V i.castSucc) 1 - (w i : EndCap[X])).prod =
      (List.ofFn fun j => -localizedEquivariantChernCap X (V (u j).castSucc) 1 -
        (w (u j) : EndCap[X])).prod := by
  have occ (j) : u j ∉ (Finset.univ.map u)ᶜ := by simp
  have off (i) (h : i ∉ Set.range u) : i ∈ (Finset.univ.map u)ᶜ := by simpa using h
  constructor
  · refine (bigJFixed_prod_reorder u _ (fun i h => ite_eq_left (off i h)) ?_).trans ?_
    · intro i j
      simp only [ite_eq_right (occ i), ite_eq_right (occ j)]
      exact commute_localizedEquivariantChernCap X _ _ (hr i) (hr j) _ _
    · simp only [ite_eq_right (occ _)]
  · refine (bigJFixed_prod_reorder u _ (fun i h => ite_eq_left (off i h)) ?_).trans ?_
    · intro i j
      simp only [ite_eq_right (occ i), ite_eq_right (occ j), he]
      have c₁ := commute_localizedEquivariantChernCap X _ _ (hv (u i).castSucc) (hv (u j).castSucc) 1 1
      have c₂ := commute_localizedEquivariantChernCap X _ _ (hv (u i).castSucc) (hu j) 1 1
      have c₃ := commute_localizedEquivariantChernCap X _ _ (hu i) (hv (u j).castSucc) 1 1
      have c₄ := commute_localizedEquivariantChernCap X _ _ (hu i) (hu j) 1 1
      exact (c₁.neg_left.neg_right.sub_right c₂.neg_left).sub_left (c₃.neg_right.sub_right c₄)
    · simp only [ite_eq_right (occ _)]

end HodgeAtoms
