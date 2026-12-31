module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The canonical projection cells of the lift defining `twoFibreProductBaseChange`, from the
corresponding projections of the source: the inverses of the two cells constructed together with
that lift by `twoFibreProductLiftWithCells`. -/
def StackOver.twoFibreProductBaseChangeCells {B : Scheme.{u}} {X Y Z W : StackOver B}
    (qX : StackOver.Hom X Z) (qY : StackOver.Hom Y Z) (c : StackOver.Hom W Z)
    (f : StackOver.Hom X Y)
    (θf : @Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
        (G := Z.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp f.left qY.left) qX.left) :
    let L : (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶
        (StackOver.twoFibreProduct qY c).X.toSchPseudofunctor :=
      (StackOver.twoFibreProductBaseChange qX qY c f θf).left
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qX.left c.left ≫ f.left :
        (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qY.left c.left) ×
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qX.left c.left ≅
      L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qY.left c.left) :=
  let qXL : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qX.left
  let qYL : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := qY.left
  let cL : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := c.left
  let fL : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := f.left
  let p : (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL cL
  let E := StackOver.twoFibreProductLiftWithCells qY c
    (StackOver.Hom.mk' (p ≫ fL)
      (fun T x => f.str_app T ((p.app ⟨op T⟩).toFunctor.obj x)))
    (StackOver.twoFibreProductSnd qX c)
    ((α_ p fL qYL) ≪≫ whiskerLeftIso p θf ≪≫ twoFibreProductComm.{u, u + 1} qXL cL)
  (E.2.1.symm, E.2.2.symm)

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))

/-- The relative diagram induced by a morphism over the classifying stack. -/
@[blueprint "edidin_graham_relative_mixed_spaces"]
def EdidinGrahamRelativeMixedSpaces.inducedDiagram {t : ℕ} {Q : StackOver S}
    {q : StackOver.Hom Q (BT t)} (D : EdidinGrahamRelativeMixedSpaces q) (v d : ℤ) :
    EdidinGrahamRelativeMixedDiagram D v d := by
  let stage (a : EdidinGrahamStablePair (K := K) t v d) :
      StackOver.Hom (a.mixed q) (a.mixed D.baseAction) :=
    StackOver.twoFibreProductBaseChange q D.baseAction a.classifying D.map D.overBT
  let stageCells (a : EdidinGrahamStablePair (K := K) t v d) :=
    StackOver.twoFibreProductBaseChangeCells q D.baseAction a.classifying D.map D.overBT
  let commonData (a c : EdidinGrahamStablePair (K := K) t v d) :=
    let f : (a.common c q).X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
      (a.commonFst c q).left
    let g : (a.common c q).X.toSchPseudofunctor ⟶ (c.mixed q).X.toSchPseudofunctor :=
      (a.commonSnd c q).left
    let p : (a.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor :=
      (a.toQuotient q).left
    let r : (c.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor :=
      (c.toQuotient q).left
    let p' : (a.mixed D.baseAction).X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor :=
      (a.toQuotient D.baseAction).left
    let r' : (c.mixed D.baseAction).X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor :=
      (c.toQuotient D.baseAction).left
    let m : Q.X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor := D.map.left
    let A : (a.mixed q).X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor :=
      (stage a).left
    let C : (c.mixed q).X.toSchPseudofunctor ⟶ (c.mixed D.baseAction).X.toSchPseudofunctor :=
      (stage c).left
    let e₁ : p ≫ m ≅ A ≫ p' := (stageCells a).1
    let e₂ : r ≫ m ≅ C ≫ r' := (stageCells c).1
    let comm : f ≫ p ≅ g ≫ r := twoFibreProductComm.{u, u + 1} p r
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
    StackOver.twoFibreProductLiftWithCells (a.toQuotient D.baseAction)
      (c.toQuotient D.baseAction) firstLeg secondLeg θ
  exact
    { stage := stage
      stageQuotient := fun a => (stageCells a).1
      stageTorsor := fun a => (stageCells a).2
      common := fun a c => (commonData a c).1
      fstCell := fun a c => (commonData a c).2.1.symm
      sndCell := fun a c => (commonData a c).2.2.symm }

end HodgeAtoms.Stack
