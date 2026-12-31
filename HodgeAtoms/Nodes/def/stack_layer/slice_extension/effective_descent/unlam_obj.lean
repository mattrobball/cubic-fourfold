module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam_pull_hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam_id
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam_comp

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

section Comparison

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

section Unlam

variable {T : C} {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ T}
  (D : (sliceExtension F).DescentData f) (g : T ⟶ S)

/-- Transfer descent data to the slice using a presentation of its objects. -/
def unlamObjOfMk (w : ∀ i, X i ⟶ S) (x : ∀ i, F.obj ⟨op (Over.mk (w i))⟩)
    (hobj : D.obj = fun i => SliceExtension.mk (w i) (x i)) (hw : ∀ i, f i ≫ g = w i) :
    F.DescentData (fun i => Over.homMk (U := Over.mk (w i)) (V := Over.mk g) (f i) (hw i)) := by
  rcases D with ⟨a, hom, hpull, hself, hcomp⟩
  change a = _ at hobj
  subst a
  refine
    { obj := x
      hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =>
        unlam f₁ f₂ (hom q.left f₁.left f₂.left (by rw [← hf₁]; rfl) (by rw [← hf₂]; rfl))
      pullHom_hom := ?_
      hom_self := ?_
      hom_comp := ?_ }
  · intro Y' Y g' q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
    refine (unlam_pullHom f₁ f₂ _ g' gf₁ gf₂ hgf₁ hgf₂).trans ?_
    congr 1
    exact hpull g'.left q.left q'.left (congrArg (Over.forget S).map hq)
      f₁.left f₂.left (congrArg (Over.forget S).map hf₁) (congrArg (Over.forget S).map hf₂)
      gf₁.left gf₂.left (congrArg (Over.forget S).map hgf₁) (congrArg (Over.forget S).map hgf₂)
  · intro Y q i f' hf
    rw [hself _ _ (by rw [← hf]; rfl)]
    exact unlam_id _ _
  · intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
    refine (unlam_comp f₁ f₂ f₃ _ _).trans ?_
    congr 1
    exact hcomp _ _ _ _ _ _ _

variable (hg : ∀ i, f i ≫ g = SliceExtension.g (D.obj i))

/-- A descent datum of the slice extension whose structure maps glue to `g`, as a descent datum
of `F` over `(T, g)`. -/
def unlamObj : F.DescentData
    (fun i => Over.homMk (U := Over.mk (SliceExtension.g (D.obj i))) (V := Over.mk g) (f i) (hg i)) :=
  unlamObjOfMk D g (fun i => SliceExtension.g (D.obj i))
    (fun i => (SliceExtension.base_eq (D.obj i)).symm ▸ (D.obj i).1.fiber)
    (funext fun i => (SliceExtension.mk_eta (D.obj i)).symm) hg

end Unlam

end Comparison

end HodgeAtoms.Stack
