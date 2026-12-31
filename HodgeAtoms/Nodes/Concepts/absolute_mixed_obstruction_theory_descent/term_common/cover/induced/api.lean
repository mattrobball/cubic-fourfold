module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))

/-- At a stage of the induced diagram, the cell to the two parameter stacks
is compatible with the cells to the classifying stack. -/
theorem inducedDiagram_stageCells_app {t : ℕ} {Q : StackOver S} {q : StackOver.Hom Q (BT t)}
    (D : EdidinGrahamRelativeMixedSpaces q) (v d : ℤ) (a : EdidinGrahamStablePair (K := K) t v d)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (a.mixed q).X.toSchPseudofunctor.obj V) :
    (D.baseAction.left.app V).toFunctor.map
          (cellAt ((D.inducedDiagram v d).stageQuotient a).inv V z) ≫
        cellAt D.overBT.hom V (((a.toQuotient q).left.app V).toFunctor.obj z) ≫
        cellAt (twoFibreProductComm.{0, 1} q.left a.classifying.left).hom V z =
      cellAt (twoFibreProductComm.{0, 1} D.baseAction.left a.classifying.left).hom V
          ((((D.inducedDiagram v d).stage a).left.app V).toFunctor.obj z) ≫
        (a.classifying.left.app V).toFunctor.map
          (cellAt ((D.inducedDiagram v d).stageTorsor a).inv V z) := by
  let qX := q
  let qY := D.baseAction
  let c := a.classifying
  let u := D.map
  let θf := D.overBT
  let π₁X : (a.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} q.left c.left
  let uL : Q.X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor := u.left
  have h := StackOver.twoFibreProductLiftWithCells_comm qY c
    (StackOver.Hom.mk' (π₁X ≫ uL)
      (fun U x => u.str_app U ((π₁X.app ⟨Opposite.op U⟩).toFunctor.obj x)))
    (StackOver.twoFibreProductSnd qX c)
    ((α_ π₁X uL qY.left) ≪≫ (Bicategory.whiskerLeftIso π₁X θf) ≪≫
      twoFibreProductComm.{0, 1} qX.left c.left)
  have hp := congrArg (fun n => (n.as.app V).toNatTrans.app z) h
  have w : ∀ {C : Type 1} [Category.{0} C] {x₀ x₁ x₂ x₃ x₄ : C} (a₁ : x₀ ⟶ x₁) (a₂ : x₁ ⟶ x₂)
      (a₃ : x₂ ⟶ x₃) (b₁ : x₀ ⟶ x₄) (b₂ : x₄ ⟶ x₃),
      a₁ ≫ 𝟙 _ ≫ a₂ ≫ a₃ = 𝟙 _ ≫ b₁ ≫ 𝟙 _ ≫ b₂ → a₁ ≫ a₂ ≫ a₃ = b₁ ≫ b₂ := by
    intro C _ x₀ x₁ x₂ x₃ x₄ a₁ a₂ a₃ b₁ b₂ e
    simpa only [Category.id_comp] using e
  exact w _ _ _ _ _ hp

/-- The induced map of common spaces is compatible with the comparisons of the
two projections to the original stack. -/
theorem inducedDiagram_commonCell_app {t : ℕ} {Q : StackOver S} {q : StackOver.Hom Q (BT t)}
    (D : EdidinGrahamRelativeMixedSpaces q) (v d : ℤ)
    (a c : EdidinGrahamStablePair (K := K) t v d)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (a.common c q).X.toSchPseudofunctor.obj V) :
    ((a.toQuotient D.baseAction).left.app V).toFunctor.map
          (cellAt ((D.inducedDiagram v d).fstCell a c).inv V x) ≫
        cellAt ((D.inducedDiagram v d).stageQuotient a).inv V
          (((a.commonFst c q).left.app V).toFunctor.obj x) ≫
        (D.map.left.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1}
          (a.toQuotient q).left (c.toQuotient q).left).hom V x) ≫
        cellAt ((D.inducedDiagram v d).stageQuotient c).hom V
          (((a.commonSnd c q).left.app V).toFunctor.obj x) =
      cellAt (twoFibreProductComm.{0, 1} (a.toQuotient D.baseAction).left
          (c.toQuotient D.baseAction).left).hom V
          ((((D.inducedDiagram v d).common a c).left.app V).toFunctor.obj x) ≫
        ((c.toQuotient D.baseAction).left.app V).toFunctor.map
          (cellAt ((D.inducedDiagram v d).sndCell a c).inv V x) := by
  let diag := D.inducedDiagram v d
  let stage := diag.stage
  let f : (a.common c q).X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
    (a.commonFst c q).left
  let g : (a.common c q).X.toSchPseudofunctor ⟶ (c.mixed q).X.toSchPseudofunctor :=
    (a.commonSnd c q).left
  let p : (a.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := (a.toQuotient q).left
  let r : (c.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := (c.toQuotient q).left
  let p' : (a.mixed D.baseAction).X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor :=
    (a.toQuotient D.baseAction).left
  let r' : (c.mixed D.baseAction).X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor :=
    (c.toQuotient D.baseAction).left
  let m : Q.X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor := D.map.left
  let A : (a.mixed q).X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor :=
    (stage a).left
  let C : (c.mixed q).X.toSchPseudofunctor ⟶ (c.mixed D.baseAction).X.toSchPseudofunctor :=
    (stage c).left
  let e₁ : p ≫ m ≅ A ≫ p' := diag.stageQuotient a
  let e₂ : r ≫ m ≅ C ≫ r' := diag.stageQuotient c
  let comm : f ≫ p ≅ g ≫ r := twoFibreProductComm.{0, 1} p r
  let θ : (f ≫ A) ≫ p' ≅ (g ≫ C) ≫ r' :=
    (α_ f A p') ≪≫ whiskerLeftIso f e₁.symm ≪≫ (α_ f p m).symm ≪≫
      whiskerRightIso comm m ≪≫ (α_ g r m) ≪≫ whiskerLeftIso g e₂ ≪≫ (α_ g C r').symm
  let firstLeg : StackOver.Hom (a.common c q) (a.mixed D.baseAction) :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (a.common c q).toOver (a.mixed q).toOver (a.mixed D.baseAction).toOver
      (a.commonFst c q) (stage a)
  let secondLeg : StackOver.Hom (a.common c q) (c.mixed D.baseAction) :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (a.common c q).toOver (c.mixed q).toOver (c.mixed D.baseAction).toOver
      (a.commonSnd c q) (stage c)
  have h := StackOver.twoFibreProductLiftWithCells_comm (a.toQuotient D.baseAction)
    (c.toQuotient D.baseAction) firstLeg secondLeg θ
  have hp := congrArg (fun n => (n.as.app V).toNatTrans.app x) h
  have w : ∀ {E : Type 1} [Category.{0} E] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : E} (a₁ : x₀ ⟶ x₁)
      (a₂ : x₁ ⟶ x₂) (a₃ : x₂ ⟶ x₃) (a₄ : x₃ ⟶ x₄) (b₁ : x₀ ⟶ x₅) (b₂ : x₅ ⟶ x₄),
      a₁ ≫ 𝟙 _ ≫ a₂ ≫ 𝟙 _ ≫ a₃ ≫ 𝟙 _ ≫ a₄ ≫ 𝟙 _ = 𝟙 _ ≫ b₁ ≫ 𝟙 _ ≫ b₂ →
        a₁ ≫ a₂ ≫ a₃ ≫ a₄ = b₁ ≫ b₂ := by
    intro E _ x₀ x₁ x₂ x₃ x₄ x₅ x₆ a₁ a₂ a₃ a₄ b₁ b₂ e
    simpa only [Category.id_comp, Category.comp_id] using e
  exact w (x₆ := ((p'.app V).toFunctor.obj ((firstLeg.left.app V).toFunctor.obj x))) _ _ _ _ _ _ hp

end HodgeAtoms
