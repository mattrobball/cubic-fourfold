module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked
import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.stage_arrow

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ} {v d : ℤ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "uMap(" a ", " q ")" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q (a).classifying).left
    (schemeStackMap (a).pair.torsorObject.π.left) :
      StackInGroupoids.Hom ((a).principalCover q).X (schemeStack (a).pair.torsorObject.E.left))

theorem exists_frame_of_stage {X : AffineEquivariantDMStack k r}
    {act : DmStackGroupAction (G := (Tgrp).X) X.toStackOver.X X.toStackOver.toBase}
    {a : EdidinGrahamStablePair (K := k) r v d}
    -- the arrow on the mixed space
    (hM : IsDeligneMumford (a.mixed (qMap X)).X)
    {f : StackInGroupoids.Hom (a.mixed (qMap X)).X
      (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction).X}
    (hB : IsAlgebraicStack (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction).X)
    (CM : RelativeDmCotangentPresentation f)
    {N : DerivedCategory (DifferentialStackModules (a.mixed (qMap X)).X)}
    (ν : N ⟶ CM.cotangentObject hM hB)
    -- the equivariant arrow on the stack
    (C : RelativeDmCotangentPresentation X.toStackOver.toBase)
    {K : DerivedCategory (DifferentialStackModules X.toStackOver.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject X.isDM.1
      (schemeStack_isDeligneMumford Sₖ).isAlgebraicStack))
    (desc : EquivariantActionGroupoidDescent Sₖ (Tgrp).X X.isDM.1 act K
      (groupSchemeActionProduct_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
      (smallEtaleHasDerivedCategory _)) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hTriple := groupSchemeActionTriple_isDeligneMumford T M hX
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let Z := a.mixed q
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := hM
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    (∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (hP : IsDeligneMumford P.X)
      (O : DmTorsorActionOverlap cover p act)
      (C' : RelativeDmCotangentPresentation u),
      IsTwoCartesian cover p (a.toQuotient q).left (stackActionQuotientAtlasMap T X.stack X.action).left ∧
      IsTwoCartesian p u M.toBase t ∧
      O.transition = (a.cechActionTransition q M p e).val ∧
      let Zcot := (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell
        CM C').val
      let Xcot := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e C C').val
      IsIso Zcot ∧ IsIso Xcot ∧
      ∃ j : (dmStackDerivedPullback cover hZ hP).obj N ≅
          (dmStackDerivedPullback p hX hP).obj K,
        DmEquivariantTorsorObjectMarking cover p act O hX hP hZ hGX
          hTriple j desc ∧
        let trunc := (DerivedCategory.TStructure.t (C := DifferentialStackModules P.X)).truncGE (-1)
        (dmStackDerivedPullback cover hZ hP).map ν ≫ Zcot ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
          j.hom ≫ dmTruncatedPullback p hX hP φ ≫ trunc.map Xcot) →
    ∃ 𝔣 : GoodPairTorsorFrame X act a,
      𝔣.Descends hM hB CM (ν ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) C φ desc := by
  refine fun data => ?_
  exact data.elim fun p hp => hp.elim fun e he => he.elim fun b hb =>
    hb.elim fun qb hq => hq.elim fun cell hc => hc.elim fun hP hd =>
    hd.elim fun O ho => ho.elim fun C' H =>
    let frame : GoodPairTorsorFrame X act a := ⟨p, e, hP, O, H.1, H.2.1, H.2.2.1⟩
    ⟨frame, GoodPairTorsorFrame.descends_of_marked frame hM hB CM ν C φ desc b qb cell C' H.2.2.2⟩

end HodgeAtoms
