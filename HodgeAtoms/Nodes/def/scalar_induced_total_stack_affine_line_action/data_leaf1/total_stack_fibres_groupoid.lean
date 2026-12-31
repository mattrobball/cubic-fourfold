module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import Mathlib.CategoryTheory.Groupoid
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

@[expose] public section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc v u

/-- Total fibres are groupoids when base and fibre are groupoid-valued. -/
@[blueprint "total_stack_fibres_groupoid"]
theorem totalStack_fibres_groupoid {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hXgroupoid : ∀ T : C, IsGroupoid (X.obj ⟨op T⟩))
    (hPgroupoid : ∀ x : X.CoGrothendieck, IsGroupoid (P.obj ⟨op x⟩)) :
    ∀ T : C, IsGroupoid ((totalStack P).obj ⟨op T⟩) := by
  intro T
  change IsGroupoid
    (Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P))
  let F := (ι X T).op.toPseudofunctor.comp P
  have hF (S : X.obj ⟨op T⟩) : IsGroupoid (F.obj ⟨op S⟩) := by
    exact hPgroupoid ((ι X T).obj S)
  letI : ∀ S : X.obj ⟨op T⟩, IsGroupoid (F.obj ⟨op S⟩) := hF
  letI : IsGroupoid (X.obj ⟨op T⟩) := hXgroupoid T
  letI : Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget F) := by
    infer_instance
  exact ⟨fun f =>
    isIso_of_reflects_iso f (Pseudofunctor.CoGrothendieck.forget F)⟩

end HodgeAtoms.Stack
