module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.top_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.mixed_projection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A proper equivariant map presenting a closed substack class on the
quotient presents its pullback at every common positive-codimension stage. -/
theorem equivariantChowPushforward_top_eval_of_quotient
    (V U : AffineEquivariantDMStack k r)
    (hV : Nonempty (GeometricPoint V.toStackOver.X))
    (hU : Nonempty (GeometricPoint U.toStackOver.X))
    (hX : IsSeparatedDMFiniteType (stackActionQuotient Tgrp V.stack V.action))
    (hY : IsSeparatedDMFiniteType (stackActionQuotient Tgrp U.stack U.action))
    (j : V.action.action ⟶ U.action.action)
    (hj : IsProperMorphismDMStacks V.isDM U.isDM
      (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j))
    (hp : IsProperMorphismDMStacks hX hY
      (stackActionQuotientMap Tgrp V.stack U.stack V.action U.action j))
    (J : ClosedSubstack (stackActionQuotient Tgrp U.stack U.action).X)
    (i : ℤ)
    (hx : chowProperPushforward k (i-r) hX hY
        (stackActionQuotientMap Tgrp V.stack U.stack V.action U.action j) hp
        (closedSubstackFundamentalChowClass _ hX (ClosedSubstack.top _) (i-r)) =
      closedSubstackFundamentalChowClass _ hY J (i-r))
    (a : EdidinGrahamStablePair (K := k) r i U.toStackOver.chowDimension)
    (ha : 0 < a.codim) (hv : V.toStackOver.chowDimension - i < a.codim) :
    let qU := stackActionQuotientForget Tgrp U.stack U.action
    equivariantChowEval U i hU a (equivariantChowPushforward V U j hj i
      (equivariantChowFundamentalClass V i hV)) =
        closedSubstackFundamentalChowClass (a.mixed qU) ((U.comparisons i).mixedDM a)
          (J.inverseImage (a.toQuotient qU).left) (i + a.pair.dimension - r) := by
  intro qU
  let b : EdidinGrahamStablePair (K := k) r i V.toStackOver.chowDimension :=
    ⟨a.codim, hv, a.pair, a.classifying, a.classifies⟩
  let qV := stackActionQuotientForget Tgrp V.stack V.action
  let hA := (U.comparisons i).mixedDM a
  let hB := (V.comparisons i).mixedDM b
  let m : StackOver.Hom (b.mixed qV) (a.mixed qU) :=
    stackActionMixedQuotientMapAlong Tgrp V.stack V.action a.classifying U.stack U.action j
  have hm : IsProperMorphismDMStacks hB hA m :=
    (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      V.stack U.stack V.action U.action V.isDM U.isDM j).2.2.2.1 hB hA hj
  obtain ⟨hf, hd⟩ := mixed_toQuotient_flat_pure_of_DM U hU hY a ha
  obtain ⟨hf', hd'⟩ := mixed_toQuotient_flat_pure_of_DM V hV hX b ha
  rw [equivariantChowPushforward_atAnyStablePair V U j hj i hV hU b a.stableRange]
  refine (equivariantChowPushforwardAtStablePair_eval V U j hj i hV hU b a.stableRange
    hB hA hm _).trans ?_
  refine (congrArg (chowProperPushforward k (i + a.pair.dimension - r) hB hA m hm)
    (equivariantChowFundamentalClass_eval V i hV b)).trans ?_
  exact chowProperPushforward_top_baseChange hX hY hB hA _ hp m hm (a.toQuotient qU)
    hf a.pair.dimension hd (b.toQuotient qV) hf' hd' (mixedQuotientMap_isTwoCartesian V U j a)
    J (i-r) (i + a.pair.dimension - r) (by omega) hx

end HodgeAtoms.Stack
