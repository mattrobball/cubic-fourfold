module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_to_descent_data_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_obj_unlam_obj_iso
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) (J : GrothendieckTopology C)

/-- If `J` is subcanonical and `F` is a stack for `J.over S`, then for every `J`-covering sieve `R`
on `T`, the functor from the fibre of the slice extension over `T` to descent data along the arrows
of `R` is essentially surjective. Library material: offer upstream. -/
@[blueprint "def.stack_layer.slice_extension.effective_descent"]
theorem sliceExtension_effectiveDescent [J.Subcanonical] (hF : F.IsStack (J.over S))
    {T : C} (R : Sieve T) (hR : R ∈ J T) :
    ((sliceExtension F).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).EssSurj := by
  refine ⟨fun D => ?_⟩
  have hS : Presieve.IsSheafFor (yoneda.obj S) R.arrows :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J) (yoneda.obj S)) R hR
  let fam : Presieve.FamilyOfElements (yoneda.obj S) R.arrows :=
    fun Y h hh => (SliceExtension.g (D.obj ⟨Over.mk h, hh⟩))
  have hfam : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ h₁ h₂ hh₁ hh₂ comm
    change g₁ ≫ fam h₁ hh₁ = g₂ ≫ fam h₂ hh₂
    have hhom := SliceExtension.g_eq_of_hom (D.hom (g₁ ≫ h₁)
      (i₁ := ⟨Over.mk h₁, hh₁⟩) (i₂ := ⟨Over.mk h₂, hh₂⟩) g₁ g₂ rfl comm.symm)
    exact (SliceExtension.pullObj_g g₁ (D.obj ⟨Over.mk h₁, hh₁⟩)).symm.trans
      (hhom.trans (SliceExtension.pullObj_g g₂ (D.obj ⟨Over.mk h₂, hh₂⟩)))
  obtain ⟨g, hg, -⟩ := hS fam hfam
  have hgi : ∀ i : R.arrows.category, i.obj.hom ≫ g = (SliceExtension.g (D.obj i)) := fun i => hg _ i.property
  let φ (i : R.arrows.category) :
      Over.mk (SliceExtension.g (D.obj i)) ⟶ Over.mk g := Over.homMk (i.obj.hom) (hgi i)
  have hcov : Sieve.ofArrows _ φ ∈ (J.over S) (Over.mk g) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    have h := hR
    rw [← Sieve.ofArrows_category R] at h
    exact h
  have : F.IsStack (J.over S) := hF
  have := F.isEquivalence_toDescentData (J := J.over S) φ hcov
  let D' := unlamObj D g hgi
  let x := (F.toDescentData φ).objPreimage D'
  let α : (F.toDescentData φ).obj x ≅ D' :=
    (F.toDescentData φ).objObjPreimageIso D'
  exact ⟨SliceExtension.mk g x, ⟨(lamToDescentDataIso φ x).symm ≪≫
    (lamFunctor φ).mapIso α ≪≫ lamObjUnlamObjIso D g hgi⟩⟩

end HodgeAtoms.Stack

