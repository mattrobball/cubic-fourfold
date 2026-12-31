module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_obj
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam_obj
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_hom_eq_lam_g

public section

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

section Comparison

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

section Unlam

variable {T : C} {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ T}
  (D : (sliceExtension F).DescentData f) (g : T ⟶ S) (hg : ∀ i, f i ≫ g = SliceExtension.g (D.obj i))

/-- `lamObj` undoes `unlamObj`. -/
def lamObjUnlamObjIso :
    lamObj (fun i =>
      Over.homMk (U := Over.mk (SliceExtension.g (D.obj i))) (V := Over.mk g) (f i) (hg i))
      (unlamObj D g hg) ≅ D := by
  suffices aux : ∀ (w : ∀ i, X i ⟶ S) (x : ∀ i, F.obj ⟨op (Over.mk (w i))⟩)
      (E : (sliceExtension F).DescentData f)
      (hobj : E.obj = fun i => SliceExtension.mk (w i) (x i)) (hw : ∀ i, f i ≫ g = w i),
      lamObj (fun i => Over.homMk (U := Over.mk (w i)) (V := Over.mk g) (f i) (hw i))
        (unlamObjOfMk E g w x hobj hw) ≅ E by
    exact aux (fun i => SliceExtension.g (D.obj i))
      (fun i => (SliceExtension.base_eq (D.obj i)).symm ▸ (D.obj i).1.fiber) D
      (funext fun i => (SliceExtension.mk_eta (D.obj i)).symm) hg
  intro w x E hobj hw
  rcases E with ⟨a, hom, hpull, hself, hcomp⟩
  change a = _ at hobj
  subst a
  let φ := fun i => Over.homMk (U := Over.mk (w i)) (V := Over.mk g) (f i) (hw i)
  refine Pseudofunctor.DescentData.isoMk (fun i => Iso.refl (SliceExtension.mk (w i) (x i))) ?_
  intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  simp only [Iso.refl_hom]
  erw [((sliceExtension F).map f₁.op.toLoc).toFunctor.map_id (SliceExtension.mk (w i₁) (x i₁)),
    ((sliceExtension F).map f₂.op.toLoc).toFunctor.map_id (SliceExtension.mk (w i₂) (x i₂)),
    Category.id_comp, Category.comp_id]
  change hom q f₁ f₂ hf₁ hf₂ =
    lamHom φ (unlamObjOfMk ⟨_, hom, hpull, hself, hcomp⟩ g w x rfl hw) q f₁ f₂ hf₁ hf₂
  rw [lamHom_eq_lamG]
  exact (lamG_unlam (x₁ := x i₁) (x₂ := x i₂)
    (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₁)) f₁ (fac_w φ hf₁))
    (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₂)) f₂ (fac_w φ hf₂))
    (hom q f₁ f₂ hf₁ hf₂)).symm

end Unlam

end Comparison

end HodgeAtoms.Stack
