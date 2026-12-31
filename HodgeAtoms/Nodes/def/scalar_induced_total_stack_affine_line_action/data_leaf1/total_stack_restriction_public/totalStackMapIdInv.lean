module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.FiberedCategory.HasFibers
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.IsoCat
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)



/-- The inverse identity comparison in the total fibre, from `e` to its
restriction along the identity map of `S`. -/
@[blueprint "HodgeAtoms.Stack.totalStackMapIdInv"]
def totalStackMapIdInv (S : C) (e : Fibre(S)) : e ⟶ (totalStackMap P (𝟙 S)).obj e where
  base := (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base
  fiber := (pbId _ e.fiber).inv ≫ pbEq (ι_mapId_inv_cart S e.base).symm e.fiber ≫
    (pbComp ((ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base))
      (cartesianLift (F := X) e.base (𝟙 S))
      e.fiber).hom



end HodgeAtoms.Stack
