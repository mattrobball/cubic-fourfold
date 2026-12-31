module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.Lemma
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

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








section SlicePullbacks

variable {Y : Over S} {X₁ X₂ : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S}





/-!
The inverse comparison, followed by the canonical Grothendieck Cartesian lift of `x₁`
along `f₁`, is the canonical lift of the strict-fibre object
`SliceExtension.mk w₁ x₁` along `f₁.left`.
-/





end SlicePullbacks

variable {X₁ X₂ Y : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S} {x₁ : F.obj ⟨op (Over.mk w₁)⟩}
  {x₂ : F.obj ⟨op (Over.mk w₂)⟩}




/-- A morphism of the fibre of the slice extension connects objects with the same structure
map to `S`. -/
lemma SliceExtension.g_eq_of_hom {T : C} {a b : ((totalProj F).Fiber T)} (φ : a ⟶ b) : (SliceExtension.g a) = (SliceExtension.g b) := by
  rw [← SliceExtension.mk_eta a, ← SliceExtension.mk_eta b] at φ
  have hφ : φ.1.base.left = 𝟙 T := by
    have := φ.2
    have h := IsHomLift.fac' (totalProj F) (𝟙 T) φ.1
    simp at h
    exact h.trans (eqToHom_refl _ _)
  have w := Over.w φ.1.base
  simp only [hφ] at w
  simpa [SliceExtension.mk, SliceExtension.g, Category.id_comp] using w.symm







end Dictionary



end HodgeAtoms.Stack
