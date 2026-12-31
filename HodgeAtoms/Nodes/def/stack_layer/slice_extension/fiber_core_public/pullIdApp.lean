module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull

public section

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







/-- The unit comparison with the identity lift, assembled in the strict fibre. -/
@[blueprint "HodgeAtoms.Stack.SliceExtension.pullIdApp"]
def pullIdApp (a : (totalProj F).Fiber T) : (pull (𝟙 T)).obj a ≅ a := by
  have := cart_isStronglyCartesian (𝟙 T) a
  letI : IsHomLift (totalProj F) (𝟙 T) (𝟙 a.1) := IsHomLift.id a.2
  let e := IsCartesian.domainUniqueUpToIso (totalProj F) (𝟙 T) (𝟙 a.1) cartesianLift[𝟙 T, a]
  letI : IsHomLift (totalProj F) (𝟙 T) e.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift (totalProj F) (𝟙 T) (𝟙 a.1) cartesianLift[𝟙 T, a]
  letI : IsHomLift (totalProj F) (𝟙 T) e.inv :=
    IsCartesian.domainUniqueUpToIso_hom_isHomLift (totalProj F) (𝟙 T) (𝟙 a.1) cartesianLift[𝟙 T, a]
  exact
    { hom := Fiber.homMk (totalProj F) T e.hom
      inv := Fiber.homMk (totalProj F) T e.inv
      hom_inv_id := Fiber.hom_ext e.hom_inv_id
      inv_hom_id := Fiber.hom_ext e.inv_hom_id }










/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
