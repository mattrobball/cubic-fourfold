module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_action_squares
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map.api
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-- Marking an arrow by its target detects equality of the two composites on it. -/
theorem costructuredArrowOverMap_reflects_square
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]
    {E : Type u} [Category.{v} E] {pA : A ⥤ E} {pB : B ⥤ E} {pC : C ⥤ E} {pD : D ⥤ E}
    (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ C) (I : C ⥤ D)
    (hF : F ⋙ pB = pA) (hG : G ⋙ pD = pB) (hH : H ⋙ pC = pA) (hI : I ⋙ pD = pC)
    (sq : ∀ q, costructuredArrowOverMap F hF q ⋙ costructuredArrowOverMap G hG q =
      costructuredArrowOverMap H hH q ⋙ costructuredArrowOverMap I hI q)
    {x y : A} (f : x ⟶ y) : HEq (G.map (F.map f)) (I.map (H.map f)) := by
  let q := pA.obj y
  let a : CostructuredArrow pA q := CostructuredArrow.mk (pA.map f)
  let b : CostructuredArrow pA q := CostructuredArrow.mk (Y := y) (𝟙 q)
  let g : a ⟶ b := CostructuredArrow.homMk f (by exact Category.comp_id (pA.map f))
  have aux : ∀ (U V : CostructuredArrow pA q ⥤ CostructuredArrow pD q),
      U = V → HEq (U.map g).left (V.map g).left := by
    rintro U _ rfl
    rfl
  have h := aux _ _ (sq q)
  rw [costructuredArrowOverMap_def F hF q, costructuredArrowOverMap_def G hG q,
    costructuredArrowOverMap_def H hH q, costructuredArrowOverMap_def I hI q] at h
  exact h

end HodgeAtoms.Stack
