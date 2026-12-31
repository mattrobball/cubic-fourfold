module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Test a projected class by a compatible pair of projections. -/
public theorem evaluation_projection_iff {A B : Type*} [Category* A] [Category* B]
    (P : A ⥤ B) {L X X' M M' : A} {Y Y' N N' : B}
    (d : L ⟶ X) (ξ : L ⟶ M) (q : X ⟶ X') (r : X' ⟶ M) (s : M ⟶ M') [Mono s]
    (b : P.obj X ⟶ Y) (q' : Y ⟶ Y') (r' : Y' ⟶ N) (s' : N ⟶ N')
    (v : P.obj M' ⟶ N')
    (hi : Function.Injective (fun x : L ⟶ M' => P.map x ≫ v))
    (hc : P.map (q ≫ r ≫ s) ≫ v = b ≫ q' ≫ r' ≫ s') :
    ξ = d ≫ (q ≫ r) ↔ P.map (ξ ≫ s) ≫ v = P.map d ≫ b ≫ (q' ≫ r') ≫ s' := by
  have h : P.map ((d ≫ q ≫ r) ≫ s) ≫ v = P.map d ≫ b ≫ (q' ≫ r') ≫ s' := by
    rw [Category.assoc, Category.assoc, P.map_comp, Category.assoc, hc, Category.assoc q']
  rw [← h]
  exact ((cancel_mono s).symm).trans hi.eq_iff.symm

end HodgeAtoms.Stack
