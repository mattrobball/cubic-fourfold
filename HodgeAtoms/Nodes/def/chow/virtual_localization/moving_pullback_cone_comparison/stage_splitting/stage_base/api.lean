module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
import all HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" Z:max => stackActionQuotientForget Tgrp (Z).stack (Z).action

/-- Let `w : Y ⟶ Z` be an equivariant map. The mixed spaces of `Y` and `Z` at the same good pair have
the same mixed space of the base, over the quotient of the good pair, and the map of mixed spaces
given by `w` commutes with their structure maps to it, for any choice of the diagrams of structure
maps. -/
theorem exists_stage_base_cell {Y Z : AffineEquivariantDMStack k r}
    (w : Y.action.action ⟶ Z.action.action) {jZ jY dZ dY : ℤ}
    (DZ : EdidinGrahamRelativeMixedDiagram (absoluteEdidinGrahamMixedSpaces (qMap Z)) jZ dZ)
    (DY : EdidinGrahamRelativeMixedDiagram (absoluteEdidinGrahamMixedSpaces (qMap Y)) jY dY)
    (a : EdidinGrahamStablePair (K := k) r jZ dZ) (hb : dY - jY < (a.codim : ℤ)) :
    let b : EdidinGrahamStablePair (K := k) r jY dY :=
      ⟨a.codim, hb, a.pair, a.classifying, a.classifies⟩
    ∃ hBase : b.mixed (absoluteEdidinGrahamMixedSpaces (qMap Y)).baseAction =
        a.mixed (absoluteEdidinGrahamMixedSpaces (qMap Z)).baseAction,
      StackInGroupoids.Hom.IsFiberwiseEquiv (eqToHom (congrArg StackOver.toOver hBase)).left ∧
      Nonempty (((eqToHom (congrArg StackOver.toOver hBase)).left ≫
          (StackOver.twoFibreProductSnd (absoluteEdidinGrahamMixedSpaces (qMap Z)).baseAction
            a.classifying).left :
          (b.mixed (absoluteEdidinGrahamMixedSpaces (qMap Y)).baseAction).X.toSchPseudofunctor ⟶
            (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
        (StackOver.twoFibreProductSnd (absoluteEdidinGrahamMixedSpaces (qMap Y)).baseAction
          a.classifying).left) ∧
      Nonempty (((stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action a.classifying
          Z.stack Z.action w).left ≫ (DZ.stage a).left :
            (b.mixed (qMap Y)).X.toSchPseudofunctor ⟶
              (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap Z)).baseAction).X.toSchPseudofunctor) ≅
        (DY.stage b).left ≫ (eqToHom (congrArg StackOver.toOver hBase)).left) := by
  intro b
  obtain ⟨emod, hem⟩ := stackActionMixedQuotientMapAlong_snd Tgrp Y.stack Y.action
    a.classifying Z.stack Z.action w
  obtain ⟨siso⟩ := nonempty_iso_of_modification_isIso emod hem
  let m := (stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action a.classifying
    Z.stack Z.action w).left
  let p := TauCeti.Stack.twoFiberProduct.snd
    (absoluteEdidinGrahamMixedSpaces (qMap Z)).baseAction.left a.classifying.left
  have he : ∀ x, (p.app x).toFunctor.IsEquivalence := by
    intro x
    letI : (((absoluteEdidinGrahamMixedSpaces (qMap Z)).baseAction.left).app x).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 ((absoluteEdidinGrahamMixedSpaces (qMap Z)).base.X.toSchPseudofunctor.obj x)).IsEquivalence
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_snd_app _ _ x
  have e : @Iso ((b.mixed (qMap Y)).X.toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((m.vcomp (DZ.stage a).left).vcomp p) ((DY.stage b).left.vcomp p) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) m (DZ.stage a).left p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m (DZ.stageTorsor a).symm ≪≫
      siso ≪≫ DY.stageTorsor b
  obtain ⟨c, _⟩ := exists_whiskerRightIso_eq_of_fullyFaithful
    (fun x => (he x).full) (fun x => (he x).faithful) e
  exact ⟨rfl, StackInGroupoids.Hom.isFiberwiseEquiv_id _,
    ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p⟩,
    ⟨c ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (DY.stage b).left).symm⟩⟩

end HodgeAtoms
