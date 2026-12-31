module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import StacksFrontier.CategoryTheory.Grothendieck.FibrewiseHom
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

universe u v w z r

/-- In the action category one can cancel on the left against arrows
over the same map of test objects, even if their group labels differ. -/
theorem action_groth_cancel_vertical
    {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {x y z : A.action.Grothendieck} (f : x ⟶ y) (g h : y ⟶ z)
    (hb : g.base.base = h.base.base) (he : f ≫ g = f ≫ h) : g = h := by
  have := action_fiber_isGroupoid A hF y.base
  refine groth_cancel f g h ?_ he
  have e : f.base ≫ g.base = f.base ≫ h.base :=
    congrArg (fun t : x ⟶ z => t.base) he
  have : IsGroupoid ((G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat).obj y.base.base) :=
    inferInstanceAs (IsGroupoid (SingleObj (G.obj y.base.base)))
  exact Stacks.CategoryTheory.Grothendieck.hom_ext_of_fiber_isIso f.base hb e

end HodgeAtoms
