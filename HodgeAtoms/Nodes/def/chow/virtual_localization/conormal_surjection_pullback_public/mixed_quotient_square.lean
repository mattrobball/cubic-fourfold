module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.classifyingSmooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The mixed map of an equivariant map at a good pair is the base change of the map of action
quotients along the projection of the mixed space. -/
theorem mixedQuotientMap_isTwoCartesian (F X : AffineEquivariantDMStack k r)
    (i : F.action.action ⟶ X.action.action) {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    IsTwoCartesian (a.toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying
        X.stack X.action i).left
      (equivariantQuotientMap F X i)
      (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left :=
  isTwoCartesian_swap (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp F.stack F.action
    a.classifying X.stack X.action i)

/-- The mixed map of an equivariant closed immersion at a good pair is a closed immersion. -/
theorem isClosedImmersion_mixedQuotientMap (F X : AffineEquivariantDMStack k r)
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    IsClosedImmersion (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying
      X.stack X.action i).left :=
  isRepresentableWith_fst_of_isTwoCartesian
    (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp F.stack F.action a.classifying
      X.stack X.action i)
    (isClosedImmersion_equivariantQuotientMap i hi)

/-- The projection of the mixed space of a good pair to the action quotient is smooth. -/
theorem EdidinGrahamStablePair.toQuotient_isRepresentableWith_smooth {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver (Grp.X Tgrp)
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :
    IsRepresentableWith (HoldsViaSome @Smooth) (a.toQuotient q).left :=
  twoFiberProductFst_isRepresentableWith_gen q.left a.classifying.left
    Q.X.isGroupoid (schemeStack a.pair.quotient.left).isGroupoid
    a.classifying_isRepresentableWith_smooth

end HodgeAtoms.Stack
