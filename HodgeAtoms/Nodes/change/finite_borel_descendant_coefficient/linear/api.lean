module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.linear.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open scoped BigOperators

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- In a ring, the product of a list with one entry replaced by a sum is the sum of the
two products. -/
theorem list_prod_set_add {R : Type} [Semiring R] (l : List R) (i : ℕ) (hi : i < l.length)
    (x y : R) :
    (l.set i (x + y)).prod = (l.set i x).prod + (l.set i y).prod := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.set, List.prod_cons]
      rw [add_mul]
    | succ i =>
      simp only [List.set, List.prod_cons]
      rw [ih i (by simpa using hi), mul_add]

/-- A list of values of a family of functions, one of whose arguments is updated, is the
original list with one entry set. -/
theorem listOfFnUpdate {α β : Type} {n : ℕ} (G : Fin n → α → β) (gamma : Fin n → α)
    (i : Fin n) (z : α) :
    List.ofFn (fun j => G j (Function.update gamma i z j)) =
      (List.ofFn (fun j => G j (gamma j))).set i.val (G i z) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    rw [List.getElem_ofFn]
    by_cases h : k = i.val
    · subst h
      rw [Function.update_self]
      rw [List.getElem_set]
      simp
    · rw [Function.update_of_ne (fun hh => h (congrArg Fin.val hh))]
      rw [List.getElem_set]
      rw [if_neg (fun hh => h hh.symm)]
      rw [List.getElem_ofFn]

/-- The finite-stage descendant coefficient is additive in each insertion slot. -/
theorem finiteBorelDescendantCoefficient_slot_add
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (gamma : Fin n → DirectSum ℕ (Hβ : Y)) (i : Fin n)
    (x y : DirectSum ℕ (Hβ : Y)) (k : Fin n → ℕ) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage
        (Function.update gamma i (x + y)) k =
      finiteBorelDescendantCoefficient d classes numerical represented support stage
        (Function.update gamma i x) k +
      finiteBorelDescendantCoefficient d classes numerical represented support stage
        (Function.update gamma i y) k := by
  classical
  letI := stage.hausdorff
  letI := stage.charts
  letI := stage.compact
  letI := stage.integral
  letI := stage.noetherian
  letI := stage.projective
  letI := stage.finiteType
  unfold finiteBorelDescendantCoefficient
  dsimp only
  by_cases h : d = 0 ∧ n < 3
  · rw [if_pos h, if_pos h, if_pos h, add_zero]
  · rw [if_neg h, if_neg h, if_neg h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    set G : Fin n → DirectSum ℕ (Hβ : Y) → DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P)) :=
      fun j => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : TopCat.of (ComplexPoint stage.P)))
        (fun t => (DirectSum.lof ℂ ℕ (Hβ : TopCat.of (ComplexPoint stage.P)) t).comp
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) t).map
            ((stage.pr j).op)).hom)) with hG
    rw [listOfFnUpdate G, listOfFnUpdate G, listOfFnUpdate G]
    have hlin : G i (x + y) = G i x + G i y := by
      rw [congrFun hG i]
      exact map_add _ x y
    rw [hlin]
    have hprod := list_prod_set_add (List.ofFn fun j => G j (gamma j)) i.val
      (by simpa using i.isLt) (G i x) (G i y)
    rw [hprod]
    split_ifs with ht
    · exact virtualBorelPushforward_add ℂ _ _ _ _ _ _ _
    · rw [add_zero]

end HodgeAtoms
