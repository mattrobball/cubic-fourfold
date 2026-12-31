module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

public section

open CategoryTheory

universe v₀ u₀ v u

namespace HodgeAtoms.Stack

@[blueprint "co_grothendieck_hom_is_iso_of_components"]
theorem coGrothendieck_hom_isIso_of_components
    {C : Type u₀} [Category.{v₀} C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
    {x y : F.CoGrothendieck} (f : x ⟶ y)
    [IsIso f.base] [IsIso f.fiber] : IsIso f := by
  let p := Pseudofunctor.CoGrothendieck.ι F x.base
  have hfac : p.map f.fiber ≫
      Pseudofunctor.CoGrothendieck.cartesianLift y.fiber f.base = f := by
    rw [HodgeAtoms.Stack.ι_map_comp_cartesianLift]
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by simp)
  have hvertical : IsIso (p.map f.fiber) := Functor.map_isIso p f.fiber
  haveI : (Pseudofunctor.CoGrothendieck.forget F).IsStronglyCartesian f.base
      (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber f.base) :=
    Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift y.fiber f.base
  have hcartesian : IsIso
      (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber f.base) :=
    Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget F) f.base _
  rw [← hfac]
  exact IsIso.comp_isIso' hvertical hcartesian

end HodgeAtoms.Stack
