module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
namespace HodgeAtoms
universe u

variable {S : Scheme.{u}} {C F : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom

/-- Iterate the binary diagonal contraction on the actual matching tower.
The prefix of ordinary labels is extended on the right, in the order in
which the matching projections remove the branches. -/
theorem bigJFixed_tower_contraction {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C F) (b : ∀ i, Hom (B i) F)
    {ν R : Type*} [Fintype ν] [CommSemiring R]
    (P : Fin n → ν → R) (Z : List ν → R)
    (ev : ∀ {m : ℕ} (e : Fin m → Fin n) (X : StackOver S),
      Hom X C → (∀ j, Hom X (B (e j))) → List ν → R)
    (base : ∀ (e : Fin 0 → Fin n) (v : List ν), v.length = n →
      ev e C (@CategoryStruct.id (Over (schemeStack S)) inferInstance C.toOver)
        (fun j => Fin.elim0 j) v = Z v)
    (step : ∀ {m : ℕ} (e : Fin (m+1) → Fin n) (v : List ν),
      v.length + (m+1) = n → (∀ j, (e j).val = v.length + j.val) →
      let h := fun j : Fin m => e j.succ
      let D := bigJFixedOrderedMatching (fun j => B (h j)) (fun j => a (h j)) (fun j => b (h j))
      let f : Hom D.1 F := cmp D.2.1 (a (e 0))
      let X := StackOver.twoFibreProduct f (b (e 0))
      let p := StackOver.twoFibreProductFst f (b (e 0))
      let q := StackOver.twoFibreProductSnd f (b (e 0))
      ev e X (cmp p D.2.1)
        (fun i => Fin.cases (motive := fun i => Hom X (B (e i)))
          q (fun j => cmp p (D.2.2 j)) i) v =
        ∑ r, P (e 0) r * ev h D.1 D.2.1 D.2.2 (v ++ [r])) :
    let D := bigJFixedOrderedMatching B a b
    ev id D.1 D.2.1 D.2.2 [] = ∑ w : Fin n → ν, (∏ j, P j (w j)) * Z (List.ofFn w) := by
  classical
  have aux (m : ℕ) (e : Fin m → Fin n) (v : List ν) (hv : v.length + m = n)
      (he : ∀ j, (e j).val = v.length + j.val) :
      let D := bigJFixedOrderedMatching (fun j => B (e j)) (fun j => a (e j)) (fun j => b (e j))
      ev e D.1 D.2.1 D.2.2 v =
        ∑ w : Fin m → ν, (∏ j, P (e j) (w j)) * Z (v ++ List.ofFn w) := by
    induction m generalizing v with
    | zero =>
      intro D
      simp only [Fintype.sum_unique, Fin.prod_univ_zero, List.ofFn_zero, List.append_nil, one_mul]
      exact base e v (by simpa using hv)
    | succ m ih =>
      intro D
      refine (step e v hv he).trans ?_
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => ν))
        (fun w => (∏ j, P (e j) (w j)) * Z (v ++ List.ofFn w)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h := ih (fun j => e j.succ) (v ++ [r]) (by simp; omega)
        (fun j => by simp only [he, Fin.val_succ, List.length_append, List.length_cons,
          List.length_nil]; omega)
      dsimp only at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fin.prod_univ_succ, List.ofFn_succ]
      simp [Fin.consEquiv, mul_assoc]
  exact aux n id [] (by simp) (by simp)

/-- With no arms the ordered matching retains the centre and its identity projection. -/
theorem bigJFixedOrderedMatching_zero (B : Fin 0 → StackOver S)
    (a : Fin 0 → Hom C F) (b : ∀ i, Hom (B i) F) :
    bigJFixedOrderedMatching B a b =
      ⟨C, @CategoryStruct.id (Over (schemeStack S)) inferInstance C.toOver, fun i => Fin.elim0 i⟩ :=
  by unfold bigJFixedOrderedMatching; rfl

end HodgeAtoms
