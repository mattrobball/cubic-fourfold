module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.Lemma
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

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







variable (J : GrothendieckTopology C)




end Dictionary

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) (J : GrothendieckTopology C)

/-- If `J` is subcanonical and `F` is a prestack for the topology `J.over S` on `C/S`, then the
slice extension of `F` is a prestack for `J`. Library material: offer upstream. -/
@[blueprint "def.stack_layer.slice_extension.is_prestack"]
theorem sliceExtension_isPrestack [J.Subcanonical] (hF : F.IsPrestack (J.over S)) :
    (sliceExtension F).IsPrestack J := by
  refine Pseudofunctor.IsPrestack.of_isPrestackFor (fun T R hR => ?_)
  rw [Pseudofunctor.isPrestackFor_iff_isSheafFor]
  intro M N fam hfam
  have hg : (SliceExtension.g M) = (SliceExtension.g N) := by
    have hS : Presieve.IsSheafFor (yoneda.obj S) R.arrows :=
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J) (yoneda.obj S)) R hR
    refine hS.isSeparatedFor.ext (fun Y f hf => ?_)
    have hmem : ((Sieve.overEquiv (Over.mk (𝟙 T))).symm R).arrows
        (Over.homMk (U := Over.mk f) (V := Over.mk (𝟙 T)) f (by simp)) := by
      rw [Sieve.overEquiv_symm_iff]; exact hf
    have hg := SliceExtension.g_eq_of_hom (fam _ hmem)
    change SliceExtension.g ((SliceExtension.pull f).obj (show ((totalProj F).Fiber T) from M)) =
      SliceExtension.g ((SliceExtension.pull f).obj (show ((totalProj F).Fiber T) from N)) at hg
    rw [SliceExtension.pullObj_g, SliceExtension.pullObj_g] at hg
    exact hg
  revert fam hfam
  let y : F.obj ⟨op (Over.mk (SliceExtension.g M))⟩ :=
    hg.symm ▸ ((SliceExtension.base_eq N).symm ▸ N.1.fiber)
  have hM : SliceExtension.mk (SliceExtension.g M)
      ((SliceExtension.base_eq M).symm ▸ M.1.fiber) = M := SliceExtension.mk_eta M
  have hN : SliceExtension.mk (SliceExtension.g M) y = N := SliceExtension.mk_eta' N hg.symm
  rw [← hM, ← hN]
  exact isSheaf_presheafHom_of_eq J (SliceExtension.g M)
    ((SliceExtension.base_eq M).symm ▸ M.1.fiber) y hF _
    (GrothendieckTopology.overEquiv_symm_mem_over (J := J)
      (Y := (Over.mk (𝟙 T) : Over T)) R hR)

end HodgeAtoms.Stack
