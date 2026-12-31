module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.cart_comp_isStronglyCartesian
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory

noncomputable section

set_option linter.style.haveILetI false

universe w w' v₁ u₁

namespace HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {S : C}
variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}}

namespace SliceExtension

variable {T T' T'' : C}

set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ g a) ⟶ Over.mk (g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (g a))⟩ := (base_eq a).symm ▸ a.1.fiber
   let d := domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (mk_eta a))
     (cartesianLift x f) : d ⟶ Subtype.val a))

/-- Hom component characterization for the API. -/
theorem pullIdApp_hom_val_api (a : (totalProj F).Fiber T) :
    (pullIdApp a).hom.1 = cartesianLift[𝟙 T, a] := by
  have := cart_isStronglyCartesian (𝟙 T) a
  letI : IsHomLift (totalProj F) (𝟙 T) (𝟙 a.1) := IsHomLift.id a.2
  let u := IsCartesian.map (totalProj F) (𝟙 T) (𝟙 a.1) cartesianLift[𝟙 T, a]
  change u = _
  exact (Category.comp_id u).symm.trans (IsCartesian.fac (totalProj F) (𝟙 T) (𝟙 a.1) cartesianLift[𝟙 T, a])

/-- Inv component characterization for the API. -/
theorem pullIdApp_inv_fac_api (a : (totalProj F).Fiber T) :
    (pullIdApp a).inv.1 ≫ cartesianLift[𝟙 T, a] = 𝟙 a.1 := by
  have := cart_isStronglyCartesian (𝟙 T) a
  letI : IsHomLift (totalProj F) (𝟙 T) (𝟙 a.1) := IsHomLift.id a.2
  exact IsCartesian.fac (totalProj F) (𝟙 T) cartesianLift[𝟙 T, a] (𝟙 a.1)

end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
