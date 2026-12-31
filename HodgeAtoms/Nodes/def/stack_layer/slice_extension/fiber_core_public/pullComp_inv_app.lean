module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp.api

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory

noncomputable section

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

universe w w' v₁ u₁

namespace HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {S : C}
variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}}

namespace SliceExtension

variable {T T' T'' : C}













/-! ### Pullback along `h : T' ⟶ T` -/


-- Present the library lift at the target's strict-fibre representative,
-- then transport its codomain back to the original object.















@[simp] lemma pullComp_inv_app (h : T' ⟶ T) (h' : T'' ⟶ T') (a : (totalProj F).Fiber T) :
    (pullComp h h').inv.app a = (pullCompComponent h h' a).inv := by
  rw [pullComp_eq]
  rfl


/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
