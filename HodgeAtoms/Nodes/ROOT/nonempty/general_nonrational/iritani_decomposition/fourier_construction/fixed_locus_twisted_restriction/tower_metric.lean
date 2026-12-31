module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.occupied_product
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
namespace HodgeAtoms
universe u

variable {S : Scheme.{u}} {C F : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom

/-- Contract the ordinary labels of the matching tower against an arbitrary
matrix of central coordinates. Each row is evaluated on its occupied slot
while the free and output factors remain in the central evaluation. -/
theorem bigJFixed_tower_metric {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C F) (b : ∀ i, Hom (B i) F)
    {ν R : Type*} [Fintype ν] [CommSemiring R] {s : ℕ} (u : Fin n ↪ Fin s)
    (P : Fin n → ν → R) (Z : List ν → R)
    (E : ν → ν → R) (free last T : (Fin (s+1) → ν) → R)
    (hZ : ∀ w : Fin n → ν, Z (List.ofFn w) =
      ∑ v : Fin (s+1) → ν, (∏ j, E (w j) (v (u j).castSucc)) * free v * last v * T v)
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
    ev id D.1 D.2.1 D.2.2 [] =
      ∑ v : Fin (s+1) → ν, (∏ j, ∑ l, P j l * E l (v (u j).castSucc)) *
        free v * last v * T v := by
  intro D
  refine (bigJFixed_tower_contraction B a b P Z ev base step).trans ?_
  simp only [hZ, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  simp only [mul_assoc]

end HodgeAtoms
