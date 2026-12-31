module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe v u w w'

variable {B : Type u} [Category.{v} B]
variable (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, w'}) (q : B)

set_option quotPrecheck false

local notation "res" q => (Over.forget q).op.toPseudofunctor

abbrev sliceTotalObj (e : ((res q).comp F).CoGrothendieck) :
    CostructuredArrow (forget F) q :=
  CostructuredArrow.mk (Y := (⟨e.base.left, e.fiber⟩ : F.CoGrothendieck)) e.base.hom

abbrev sliceTotalHom {e e' : ((res q).comp F).CoGrothendieck} (f : e ⟶ e') :
    sliceTotalObj F q e ⟶ sliceTotalObj F q e' :=
  CostructuredArrow.homMk ⟨f.base.left, f.fiber⟩ (Over.w f.base)

end HodgeAtoms.Stack
