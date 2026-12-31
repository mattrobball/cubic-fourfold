module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api

/-!
# Properties of the map of mixed spaces at a good pair
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The map of mixed spaces at a good pair is the base change of the map of action quotients along
the classifying map of the pair. -/
theorem EdidinGrahamStablePair.mixedMap_eq {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (Z X : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ X.action.action) :
    a.mixedMap Z X f =
      stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying X.stack X.action f := by
  rfl

/-- The map of mixed spaces at a good pair and the map of action quotients form a 2-Cartesian square
with the projections of the mixed spaces. -/
theorem EdidinGrahamStablePair.mixedMap_isTwoCartesian {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (Z X : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ X.action.action) :
    IsTwoCartesian (a.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left
      (a.mixedMap Z X f).left (equivariantQuotientMap Z X f)
      (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left :=
  mixedQuotientMap_isTwoCartesian Z X f a

/-- The map of mixed spaces at a good pair commutes with the projections to the quotient of the
pair. -/
theorem EdidinGrahamStablePair.mixedMap_snd {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (Z X : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ X.action.action) :
    Nonempty (@Iso ((a.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)).X.toSchPseudofunctor ⟶
        (schemeStack a.pair.quotient.left).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((a.mixedMap Z X f).left.vcomp (StackOver.twoFibreProductSnd
        (stackActionQuotientForget Tgrp X.stack X.action) a.classifying).left)
      (StackOver.twoFibreProductSnd
        (stackActionQuotientForget Tgrp Z.stack Z.action) a.classifying).left) := by
  obtain ⟨e, he⟩ := stackActionMixedQuotientMapAlong_snd Tgrp Z.stack Z.action a.classifying
    X.stack X.action f
  rw [a.mixedMap_eq Z X f]
  exact nonempty_iso_of_modification_isIso e he

end HodgeAtoms.Stack
