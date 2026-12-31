module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u v r w z u₂ v₂ u₁ v₁

/-- Canonical recovery at a composite `U ⋙ V` is the opposite of `U` followed by
canonical recovery at `V`. -/
theorem coherentActionRecoveryFunctor_comp
    {C : Type u} [Category.{v} C]
    {G' : Opposite C ⥤ GrpCat.{r}}
    {F : Pseudofunctor (LocallyDiscrete (Opposite C)) Cat.{w, z}}
    {D : Type u₂} [Category.{v₂} D]
    {E : Type u₁} [Category.{v₁} E]
    (A : CoherentGroupPresheafAction G' F)
    (hF : ∀ U : Opposite C, IsGroupoid (F.obj ⟨U⟩))
    (U : E ⥤ D) (V : D ⥤ Pseudofunctor.CoGrothendieck F) :
    coherentActionRecoveryFunctor A hF (U ⋙ V) =
      U.op ⋙ coherentActionRecoveryFunctor A hF V := by
  obtain ⟨B, rfl⟩ := A
  dsimp only [coherentActionRecoveryFunctor]
  rfl

end HodgeAtoms
