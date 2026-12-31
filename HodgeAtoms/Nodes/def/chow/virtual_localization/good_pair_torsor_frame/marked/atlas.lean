module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.reindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.group
public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)

attribute [local irreducible] StackOver.ofSlice groupSchemeActionProjectionPseudofunctor
  stackActionQuotientAtlasMap stackActionQuotientForget stackActionQuotient
/-- The good-pair cover of the fixed stack admits Cartesian charts whose overlap represents
the chosen labelled cell, with the group coordinate transported by the given isomorphism. -/
theorem fixedMarkedAtlas
    (T' : Grp (Over Sₖ)) (eG : T' ≅ Tgrp)
    (w : StackActionQuotientLabelledCellWitness Tgrp D.inclusion.stack T' eG
      (groupSchemeActionProjectionPseudofunctor T'.X Fₛ)
      (trivialDmStackGroupAction T' D.inclusion.stack).smul rfl rfl)
    {i d : ℤ} (a : EdidinGrahamStablePair (K := k) 1 i d) :
    let S := Sₖ
    let T := Tgrp
    let X := D.inclusion.stack
    let A := trivialCoherentAction (yonedaGrp.obj T) X.val
    let M := StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2
    let q := stackActionQuotientForget T X A
    let act := trivialDmStackGroupAction T' D.inclusion.stack
    let proj := groupSchemeActionProjectionPseudofunctor T'.X M
    let atlas := (stackActionQuotientAtlasMap T X A).left
    let toQ := (a.toQuotient q).left
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    IsDeligneMumford P.X ∧
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X A).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X A).left))
      (O : DmTorsorActionOverlap (X := M) (G := T'.X) cover p act),
      IsTwoCartesianWithCell (a.toQuotient q).left atlas cover p sqAtlas ∧
      IsTwoCartesianWithCell M.toBase t p u e ∧
      O.transition.vcomp (actFst (G := T'.X) M.toBase) =
        (a.cechGroupTransition q).vcomp (schemeStackMap eG.inv.hom.hom.left) ∧
      let first := TauCeti.Stack.twoFiberProduct.fst.{1,0} cover cover
      let second := TauCeti.Stack.twoFiberProduct.snd.{1,0} cover cover
      O.transition.vcomp proj = first.vcomp p ∧
      let routeA := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) O.afterAction atlas ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) O.transition act.smul atlas ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) O.transition w.cell.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) O.transition proj atlas).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) O.before.symm atlas
      let routeB := Bicategory.associator (B := SchPseudofunctor.{0}) second p atlas ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) second sqAtlas.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) second cover toQ).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm cover cover).symm toQ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) first cover toQ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) first sqAtlas ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) first p atlas).symm
      routeA.hom = routeB.hom := by
  exact fixedMarkedAtlas_of_label (D := D) T' eG w a (fixedAtlasGroupLabel (D := D) T' eG w)
end HodgeAtoms
