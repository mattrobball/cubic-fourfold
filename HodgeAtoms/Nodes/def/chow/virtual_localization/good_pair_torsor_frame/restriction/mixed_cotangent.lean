module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends


import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.base
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.scheme
import HodgeAtoms.Nodes.Concepts.good_pair_torsor_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.stage_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public noncomputable section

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

/-- The mixed cotangent comparison over the principal cover is invertible. -/
theorem goodPairMixedCotangent_isIso {X : AffineEquivariantDMStack k r}
    {a : EdidinGrahamStablePair (K := k) r v d}
    (hP : IsDeligneMumford (a.principalCover (qMap X)).X)
    -- the arrow on the mixed space
    (hM : IsDeligneMumford (a.mixed (qMap X)).X)
    {f : StackInGroupoids.Hom (a.mixed (qMap X)).X
      (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction).X}
    (hB : IsAlgebraicStack (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction).X)
    (CM : RelativeDmCotangentPresentation f) :
  let q := qMap X
  let D := absoluteEdidinGrahamMixedSpaces q
  let P := a.principalCover q
  let U := a.pair.torsorObject
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
  let cover := (a.principalProjection q).left
  let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
  ∀ (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (C' : RelativeDmCotangentPresentation u),
    IsIso (RelativeDmCotangentDescent hM hP hB hU f u cover b cell CM C').val := by

  intro q D P U z u cover hU b hb cell C'
  obtain ⟨β⟩ := hb
  let s := (StackOver.twoFibreProductSnd D.baseAction a.classifying).left
  let π := schemeStackMap U.π.left
  have hQ := (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack
  let Z : RelativeDmCotangentPresentation z :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hM hQ hQ.nonempty_smoothAtlas.some
  obtain ⟨_, h⟩ := goodPairTorsorCotangentBaseChange a q hM
  refine isIso_relativeDmCotangentDescent_of_scheme_base hM hP hB hU hQ cover b π s
    (absoluteMixedStageSnd_isFiberwiseEquiv q a) cell (twoFibreProductComm z π)
    ?_ β CM Z C' (h Z C')
  refine Classical.choice (goodPairPrincipalProjection_scheme_ext_field a q (f ≫ s) ?_)
  intro x
  have c : (cover ≫ f ≫ s : P.X.toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅ u ≫ π :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) cover f s).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell s ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) u b s ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u β
  exact Discrete.eq_of_hom
    (X := (((cover ≫ f ≫ s).app ⟨Opposite.op x.base⟩).toFunctor.obj x.fiber).down)
    (Y := Discrete.mk (x.fiber.snd.down.as ≫ U.π.left))
    ((c.hom.as.app ⟨Opposite.op x.base⟩).toNatTrans.app x.fiber)

end HodgeAtoms
