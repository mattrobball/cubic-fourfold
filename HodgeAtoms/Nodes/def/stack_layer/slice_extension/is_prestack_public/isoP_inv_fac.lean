module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.Lemma
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

set_option linter.style.haveILetI false

noncomputable section

set_option maxHeartbeats 2000000

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-! ### Morphisms of the Grothendieck construction with a given base -/

section CoGroth

variable {B : Type u₂} [Category.{v₂} B] {G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}




end CoGroth

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Dictionary

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension




-- Transport the library lift's codomain from the strict-fibre representative.
set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))








section SlicePullbacks

variable {Y : Over S} {X₁ X₂ : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S}





/-!
The inverse comparison, followed by the canonical Grothendieck Cartesian lift of `x₁`
along `f₁`, is the canonical lift of the strict-fibre object
`SliceExtension.mk w₁ x₁` along `f₁.left`.
-/
@[reassoc (attr := simp)]
lemma isoP_inv_fac (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    (isoP f₁ x₁).inv.1 ≫ cartesianLift x₁ f₁ = cartesianLift[f₁.left, SliceExtension.mk w₁ x₁] := by
  refine (congrArg ((isoP f₁ x₁).inv.1 ≫ ·) (isoP_hom_fac f₁ x₁).symm).trans ?_
  erw [← Category.assoc, ← comp_val, Iso.inv_hom_id, id_val, Category.id_comp]





end SlicePullbacks












end Dictionary



end HodgeAtoms.Stack
