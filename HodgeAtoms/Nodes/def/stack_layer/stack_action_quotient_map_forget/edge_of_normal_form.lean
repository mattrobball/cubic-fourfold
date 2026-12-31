module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Whiskering
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.abstract_edge

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ v₅ v₆

variable {X0 : Type v₁} [Category.{v₂} X0] {Y0 : Type v₃} [Category.{v₄} Y0]
  {TY : Type v₅} [Category.{v₆} TY]

/-- The abstract edge law for an isomorphism `d` known to equal the composite of `e`, `by_`, `c`
and the inverse of `bx`. -/
theorem exists_edge_of_normalForm
    {G0 : Type*} [Category G0]
    (s : X0 ⥤ Y0) (EY : Y0 ⥤ TY) (F : X0 ⥤ TY) (UY : TY ⥤ G0)
    (qY : Y0 ⥤ G0) (qX : X0 ⥤ G0)
    (by_ : qY ≅ EY ⋙ UY) (bx : qX ≅ F ⋙ UY)
    (fM : X0 ⥤ Y0) (e : s ≅ fM) (c : fM ⋙ EY ≅ F) (d : s ⋙ qY ≅ qX)
    (hd : Functor.isoWhiskerRight e qY ≪≫ Functor.isoWhiskerLeft fM by_ ≪≫
      Functor.isoWhiskerRight c UY ≪≫ bx.symm = d) :
    ∃ a : s ⋙ EY ≅ F, ∀ x, d.hom.app x ≫ bx.hom.app x =
      by_.hom.app (s.obj x) ≫ UY.map (a.hom.app x) := by
  subst hd
  exact ⟨_, forgetComparisonEdge_abstract s EY F UY qY qX by_ bx fM e c⟩

end HodgeAtoms.Stack
