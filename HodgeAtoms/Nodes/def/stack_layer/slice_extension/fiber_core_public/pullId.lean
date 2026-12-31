module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp_hom_val
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac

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










/-- Restriction along `𝟙 T`, using the chosen canonical Cartesian lifts, is isomorphic
to the identity functor on the strict fibre over `T`. -/
@[blueprint "HodgeAtoms.Stack.SliceExtension.pullId"]
def pullId (T : C) : pull (F := F) (𝟙 T) ≅ 𝟭 _ :=
  NatIso.ofComponents pullIdApp
    (fun {a b} φ => hom_ext (by
      erw [comp_val, comp_val]
      simp only [pullIdApp_hom_val, Functor.id_map]
      exact pullMap_fac (𝟙 T) φ))







/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
