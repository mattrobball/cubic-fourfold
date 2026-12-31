module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk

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


/-- The map `g : T ⟶ S` underlying a fibre object `a` in the total projection
over `T`, obtained by projecting onto the base component of the slice object. -/
def g (a : (totalProj F).Fiber T) : T ⟶ S := by
  rcases a with ⟨A, hA⟩
  subst hA
  exact A.base.hom

@[simp] lemma base_eq (a : (totalProj F).Fiber T) : a.1.base = Over.mk (SliceExtension.g a) := by
  rcases a with ⟨A, hA⟩
  rcases A with ⟨B, fiberData⟩
  change B.left = T at hA
  cases hA
  cases B
  rfl


@[blueprint "HodgeAtoms.Stack.SliceExtension.mk_eta"]
lemma mk_eta (a : (totalProj F).Fiber T) : mk (SliceExtension.g a) ((SliceExtension.base_eq a).symm ▸ a.1.fiber) = a := by
  rcases a with ⟨A, hA⟩
  subst hA
  rcases A with ⟨B, fiberData⟩
  cases B
  rfl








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

instance cart_isStronglyCartesian (h : T' ⟶ T) (a : (totalProj F).Fiber T) :
    IsStronglyCartesian (totalProj F) h
      cartesianLift[h, a] := by
  obtain ⟨A, hA⟩ := a
  subst hA
  obtain ⟨B, x⟩ := A
  obtain ⟨U, _, g⟩ := B
  let f : Over.mk (h ≫ g) ⟶ Over.mk g := Over.homMk h rfl
  let lift := cartesianLift x f
  have : IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget F)
      ((Pseudofunctor.CoGrothendieck.forget F).map lift) lift :=
    isStronglyCartesian_homCartesianLift x f
  exact isStronglyCartesian_comp_forget (Pseudofunctor.CoGrothendieck.forget F) lift
















/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
