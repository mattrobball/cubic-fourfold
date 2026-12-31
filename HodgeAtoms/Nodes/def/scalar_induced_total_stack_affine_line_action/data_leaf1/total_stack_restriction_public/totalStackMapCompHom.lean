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

public section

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




def totalStackMapCompHom {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (e : Fibre(S₀)) :
    (totalStackMap P (h ≫ g)).obj e ⟶ (totalStackMap P h).obj ((totalStackMap P g).obj e) where
  base := (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base
  fiber := pbEq (cart_comp g h e.base) e.fiber ≫
    (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base))
      (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
        cartesianLift (F := X) e.base g) e.fiber).hom ≫
    (P.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
      (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
        (cartesianLift (F := X) e.base g) e.fiber).hom


end HodgeAtoms.Stack
