module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext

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












/-- Two morphisms into `d` agree when they agree after a strongly Cartesian arrow out of `d`. -/
lemma ext_of_cart {c d : (totalProj F).Fiber T'} {R : C} {a' : ∫ᶜ F} (k : T' ⟶ R)
    (ψ : d.1 ⟶ a') [IsStronglyCartesian (totalProj F) k ψ] {u v : c ⟶ d}
    (h : u.1 ≫ ψ = v.1 ≫ ψ) : u = v := by
  haveI hu : IsHomLift (totalProj F) (𝟙 T') u.1 := u.2
  haveI hv : IsHomLift (totalProj F) (𝟙 T') v.1 := v.2
  exact hom_ext (IsStronglyCartesian.ext (totalProj F) k ψ (𝟙 T') h)

/-! ### Pullback along `h : T' ⟶ T` -/


-- Present the library lift at the target's strict-fibre representative,
-- then transport its codomain back to the original object.

















/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
