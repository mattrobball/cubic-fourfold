module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.cell_total_paste
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell

/-!
# The unit and multiplication laws of the fixing cell

The difference between the fixing cell and the comparison of the projections is the image of the
automorphism of the points of the source. The laws of that automorphism are the hypotheses of the
unit and multiplication identities for pastings.
-/

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}} (α : B ⟶ B')
  {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B) ⟶
    sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
  {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
  (tY : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) prY)
  (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
    totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
  (c : prY ≅ actY) (cell : actY ≫ i ≅ j ≫ actX)

/-- The fixing cell: the comparison of the projection with the action, then the equivariance
cell. -/
noncomputable abbrev fixingCell : prY ≫ i ≅ j ≫ actX :=
  (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) c i :
    prY ≫ i ≅ actY ≫ i) ≪≫ cell

variable (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) cell V z ≫
          tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩ =
        equivarianceComposite α e H tY V z)

include hcell

/-- On points where the automorphism is trivial, the fixing cell followed by the translation is the
comparison of the projections. -/
theorem fixingCell_comp_of_eq_id {V : C} {z : W.obj ⟨op V⟩} (h : fixingArrow tY c V z = 𝟙 _) :
    cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) (fixingCell c cell) V z ≫
          tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩ =
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) H V z := by
  refine (fixingCell_comp α e H tY tX c cell hcell V z).trans ?_
  refine (congrArg (fun k => conjugateArrow α e k ≫ _) h).trans ?_
  exact (congrArg (fun k => k ≫ _) (conjugateArrow_id α e _)).trans (Category.id_comp _)

/-- The defect of the fixing cell is the image of the automorphism. -/
theorem cellDefect_fixingCell (V : C) (z : W.obj ⟨op V⟩) :
    cellDefect (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H (fixingCell c cell)
      V z = conjugateArrow α e (fixingArrow tY c V z) := by
  refine (congrArg (fun k => k ≫ _) (fixingCell_comp α e H tY tX c cell hcell V z)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun k => _ ≫ k) (cellTotal_comp_symm _ H V z)).trans (Category.comp_id _)

/-- The defect of the fixing cell is multiplicative if the automorphism is. -/
theorem cellDefect_fixingCell_mul {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {mF bF rF : Q ⟶ W} (d₁ : rF ≫ prY ≅ mF ≫ prY) (d₂ : rF ≫ prY ≅ bF ≫ prY)
    (d₃ : bF ≫ prY ≅ mF ≫ prY) {V : C} {x : Q.obj ⟨op V⟩}
    (h : cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₃ V x ≫
        fixingArrow tY c V ((mF.app ⟨op V⟩).toFunctor.obj x) ≫
        cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₁.symm V x =
      fixingArrow tY c V ((bF.app ⟨op V⟩).toFunctor.obj x) ≫
        cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₂.symm V x ≫
        fixingArrow tY c V ((rF.app ⟨op V⟩).toFunctor.obj x)) :
    cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor)
          (a := (bF ≫ prY) ≫ i) (b := (mF ≫ prY) ≫ i) (Bicategory.whiskerRightIso
            (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₃ i) V x ≫
        cellDefect (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H
          (fixingCell c cell) V ((mF.app ⟨op V⟩).toFunctor.obj x) ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor)
          (a := (mF ≫ prY) ≫ i) (b := (rF ≫ prY) ≫ i) (Bicategory.whiskerRightIso
            (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₁.symm i) V x =
      cellDefect (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H
          (fixingCell c cell) V ((bF.app ⟨op V⟩).toFunctor.obj x) ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor)
          (a := (bF ≫ prY) ≫ i) (b := (rF ≫ prY) ≫ i) (Bicategory.whiskerRightIso
            (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₂.symm i) V x ≫
        cellDefect (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H
          (fixingCell c cell) V ((rF.app ⟨op V⟩).toFunctor.obj x) := by
  have hD := cellDefect_fixingCell α e H tY tX c cell hcell V
  refine (congrArg₂ (fun k l => k ≫ l) (cellTotal_whiskerRight_eq_conjugateArrow α e d₃ V x)
    (congrArg₂ (fun k l => k ≫ l) (hD _)
      (cellTotal_whiskerRight_eq_conjugateArrow α e d₁.symm V x))).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun k l => k ≫ l) (hD _)
    (congrArg₂ (fun k l => k ≫ l) (cellTotal_whiskerRight_eq_conjugateArrow α e d₂.symm V x)
      (hD _))).symm
  exact conjugateArrow_square α e
    (y₁ := (prY.app ⟨op V⟩).toFunctor.obj ((bF.app ⟨op V⟩).toFunctor.obj x))
    (y₂ := (prY.app ⟨op V⟩).toFunctor.obj ((mF.app ⟨op V⟩).toFunctor.obj x))
    (y₃ := (prY.app ⟨op V⟩).toFunctor.obj ((mF.app ⟨op V⟩).toFunctor.obj x))
    (y₄ := (prY.app ⟨op V⟩).toFunctor.obj ((rF.app ⟨op V⟩).toFunctor.obj x))
    (z₂ := (prY.app ⟨op V⟩).toFunctor.obj ((bF.app ⟨op V⟩).toFunctor.obj x))
    (z₃ := (prY.app ⟨op V⟩).toFunctor.obj ((rF.app ⟨op V⟩).toFunctor.obj x)) h

end HodgeAtoms
