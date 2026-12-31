module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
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
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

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





def totalStackMapCompInv {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (e : Fibre(S₀)) :
    (totalStackMap P h).obj ((totalStackMap P g).obj e) ⟶ (totalStackMap P (h ≫ g)).obj e where
  base := (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base
  fiber :=
    let hcart :
        (ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base) ≫
          cartesianLift (F := X) e.base (h ≫ g) =
        cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
          cartesianLift (F := X) e.base g := by
      have hcomp := cartesianLift_comp_cartesianLift (G := X) (z := e.base) h g (h ≫ g) rfl
      erw [Pseudofunctor.mapComp'_eq_mapComp] at hcomp
      exact (ι_map_comp_cartesianLift (G := X) (h ≫ g)
        ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base)).trans hcomp.symm
    (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
        (cartesianLift (F := X) e.base g) e.fiber).inv ≫
      pbEq hcart.symm e.fiber ≫
      (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).inv.app e.base))
        (cartesianLift (F := X) e.base (h ≫ g)) e.fiber).hom

end HodgeAtoms.Stack
