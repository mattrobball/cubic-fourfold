module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends.api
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

theorem GoodPairTorsorFrame.descends_of_marked {X : AffineEquivariantDMStack k r}
    {act : DmStackGroupAction (G := (Tgrp).X) X.toStackOver.X X.toStackOver.toBase}
    {a : EdidinGrahamStablePair (K := k) r v d}
    (𝔣 : GoodPairTorsorFrame X act a)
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
  let q := qMap X
  let D := absoluteEdidinGrahamMixedSpaces q
  let P := a.principalCover q
  let U := a.pair.torsorObject
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
  let t := schemeStackMap U.E.hom
  let cover := (a.principalProjection q).left
  let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
  let hS := (schemeStack_isDeligneMumford Sₖ).isAlgebraicStack
  let trunc := (DerivedCategory.TStructure.t (C := DifferentialStackModules P.X)).truncGE (-1)
  ∀ (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (C' : RelativeDmCotangentPresentation u),
    let Mcot := (RelativeDmCotangentDescent hM 𝔣.isDM hB hU f u cover b cell CM C').val
    let Xcot := (RelativeDmCotangentDescent X.isDM.1 𝔣.isDM hS hU X.toStackOver.toBase u 𝔣.p t
      𝔣.overBase C C').val
    (IsIso Mcot ∧ IsIso Xcot ∧
    ∃ j : (dmStackDerivedPullback cover hM 𝔣.isDM).obj N ≅
        (dmStackDerivedPullback 𝔣.p X.isDM.1 𝔣.isDM).obj K,
      DmEquivariantTorsorObjectMarking cover 𝔣.p act 𝔣.overlap
        X.isDM.1 𝔣.isDM hM (groupSchemeActionProduct_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
        (groupSchemeActionTriple_isDeligneMumford Tgrp X.toStackOver X.isDM.1) j desc ∧
      (dmStackDerivedPullback cover hM 𝔣.isDM).map ν ≫ Mcot ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
        j.hom ≫ dmTruncatedPullback 𝔣.p X.isDM.1 𝔣.isDM φ ≫ trunc.map Xcot) →
    𝔣.Descends hM hB CM (ν ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) C φ desc := by
  refine fun b hb cell C' H => H.2.2.elim fun j mark => ?_
  exact (GoodPairTorsorFrame.descends_iff 𝔣 hM hB CM _ C φ desc).mpr
    ⟨b, hb, cell, C', H.1, H.2.1, j, mark.1, (dmTruncatedPullback_stage _ _ _ ν _).trans mark.2⟩

end HodgeAtoms
