module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.equivariance_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_independent

/-!
# The fixing cell does not depend on the comparison, for a general trivial action

The statement for any maps `actY`, `prY`, `actX`, `prX` and any translations between them.
-/

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

/-- Two cells whose components are prescribed by two comparisons `e` and `e'` of the total functors
give the same fixing cell, if `i` is full on the automorphisms of every point and the automorphism
of every point is the identity after forgetting the label. -/
theorem fixingCell_eq_of_full {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
      Cat.{w, w'}}
    (α : (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K ⟶
      B')
    {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
        (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)) ⟶
      sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    (e e' : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
        (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e.hom.app z))
    (vertical' : ∀ z, (Pseudofunctor.CoGrothendieck.forget _).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison _).obj z).base) (e'.hom.app z))
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))}
    {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
    (tY : totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) actY ≅
      totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) prY)
    (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
      totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
    (c : prY ≅ actY)
    (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
      (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)
    {b : ∀ (V : C), W.obj ⟨op V⟩ → Over S} (g : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (b V z)))
    (hl : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
      (y := pointTotal prY V z) V (g V z) (tY.hom.app ⟨V, z⟩))
    (hfull : ∀ (V : C) (z : W.obj ⟨op V⟩) (φ : (i.app ⟨op V⟩).toFunctor.obj
        ((prY.app ⟨op V⟩).toFunctor.obj z) ⟶ (i.app ⟨op V⟩).toFunctor.obj
          ((prY.app ⟨op V⟩).toFunctor.obj z)),
      ∃ h, (i.app ⟨op V⟩).toFunctor.map h = φ)
    (cell cell' : actY ≫ i ≅ j ≫ actX)
    (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩),
      EquivarianceCellIdentityAt α e H tY tX cell V z)
    (hcell' : ∀ (V : C) (z : W.obj ⟨op V⟩),
      EquivarianceCellIdentityAt α e' H tY tX cell' V z) :
    ((Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c i :
        prY ≫ i ≅ actY ≫ i) ≪≫ cell) =
      (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c i :
        prY ≫ i ≅ actY ≫ i) ≪≫ cell' := by
  refine cellTotal_ext (labelledTotalInclusion B' P.singleObjSection.toFunctor) _ _
    fun V z => ?_
  refine (cancel_mono (tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩)).mp ?_
  refine (fixingCell_comp α e H tY tX c cell hcell V z).trans
    (Eq.trans ?_ (fixingCell_comp α e' H tY tX c cell' hcell' V z).symm)
  refine congrArg (fun k => k ≫
    cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) H V z) ?_
  exact conjugateArrow_eq_of_full α e e' vertical vertical' _ (hfull V z) (fixingArrow tY c V z)
    fun τ hτ => labelled_comm_of_forget_eq_id _ (hc V z)
      (hasVerticalLabel_fixingArrow tY c (hl V z)) τ hτ

end HodgeAtoms
