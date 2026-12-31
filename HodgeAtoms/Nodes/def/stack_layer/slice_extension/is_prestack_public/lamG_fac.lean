module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.Lemma
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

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
lemma lamG_fac (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂) {x₁ : F.obj ⟨op (Over.mk w₁)⟩}
    {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    (v : (F.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂) :
    (lam f₁ f₂ v).1 ≫ cartesianLift[f₂.left, SliceExtension.mk w₂ x₂] =
      (isoP f₁ x₁).inv.1 ≫
        (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨Y, (F.map f₁.op.toLoc).toFunctor.obj x₁⟩) (Y := ⟨Over.mk w₂, x₂⟩) f₂ v) := by
  have e : (lam f₁ f₂ v).1 = (isoP f₁ x₁).inv.1 ≫ ((inclFibre (F := F) Y.left Y.hom).map v).1 ≫
      (isoP f₂ x₂).hom.1 := rfl
  rw [e]
  refine (Category.assoc _ _ _).trans (congrArg (fun t => (isoP f₁ x₁).inv.1 ≫ t) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => ((inclFibre (F := F) Y.left Y.hom).map v).1 ≫ t) (isoP_hom_fac f₂ x₂)).trans ?_
  exact ι_map_comp_cartesianLift (G := F) f₂ v



end SlicePullbacks












end Dictionary



end HodgeAtoms.Stack
