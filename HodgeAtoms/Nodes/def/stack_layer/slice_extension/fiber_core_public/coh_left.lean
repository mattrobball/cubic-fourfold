module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp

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
set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ g a) ⟶ Over.mk (g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (g a))⟩ := (base_eq a).symm ▸ a.1.fiber
   let d := domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (mk_eta a))
     (cartesianLift x f) : d ⟶ Subtype.val a))

















/-! ### The three coherence axioms, componentwise -/

variable {T₀ T₁ T₂ T₃ : C}


lemma coh_left (h : T₁ ⟶ T₀) (a : (totalProj F).Fiber T₀) :
    (pullCompComponent (𝟙 T₀) h a).hom ≫ (pull h).map (pullIdApp a).hom =
    eqToHom (by rw [Category.comp_id]) :=
  ext_of_cart h cartesianLift[h, a] (by
    erw [comp_val, eqToHom_val, Category.assoc]
    erw [pullMap_fac h (pullIdApp a).hom, pullIdApp_hom_val, pullCompComponent_hom_fac]
    exact (eqToHom_cart (Category.comp_id h) a).symm)


end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
