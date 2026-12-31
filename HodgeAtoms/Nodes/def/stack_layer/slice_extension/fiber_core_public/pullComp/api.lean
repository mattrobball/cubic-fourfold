module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp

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

-- Present the library lift at the target's strict-fibre representative,
-- then transport its codomain back to the original object.
set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ g a) ⟶ Over.mk (g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (g a))⟩ := (base_eq a).symm ▸ a.1.fiber
   let d := domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (mk_eta a))
     (cartesianLift x f) : d ⟶ Subtype.val a))

lemma pullComp_eq (h : T' ⟶ T) (h' : T'' ⟶ T') :
    pullComp h h' = NatIso.ofComponents (pullCompComponent h h')
      (fun {a b : (totalProj F).Fiber T} (φ : a ⟶ b) => by
        have hψ : IsStronglyCartesian (totalProj F) (h' ≫ h) (cartesianLift[h', (pull h).obj b] ≫ cartesianLift[h, b]) :=
          cart_comp_isStronglyCartesian h h' b
        exact ext_of_cart (h' ≫ h) (cartesianLift[h', (pull h).obj b] ≫ cartesianLift[h, b]) (by
          show ((pull (h' ≫ h)).map φ ≫ (pullCompComponent h h' b).hom).1 ≫ (cartesianLift[h', (pull h).obj b] ≫ cartesianLift[h, b]) =
            ((pullCompComponent h h' a).hom ≫ (pull h').map ((pull h).map φ)).1 ≫ (cartesianLift[h', (pull h).obj b] ≫ cartesianLift[h, b])
          erw [comp_val, comp_val]
          simp only [Category.assoc]
          erw [pullCompComponent_hom_fac h h' b, pullMap_fac (h' ≫ h) φ,
            pullMap_fac_assoc h' ((pull h).map φ), pullMap_fac h φ,
            pullCompComponent_hom_fac_assoc h h' a])) := by rfl

end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
