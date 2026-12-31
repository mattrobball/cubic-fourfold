module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.mixed_push
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.mixed_lift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Lift a mixed substack class by any proper equivariant presentation
of its class on the quotient. -/
theorem equivariantChowFlatPullback_eq_pushforward_of_quotient
    (U Z : AffineEquivariantDMStack k r)
    (hU : Nonempty (GeometricPoint U.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (i : ℤ) (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (f : U.action.action ⟶ Z.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action f).left)
    (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action f).left b.pair.dimension)
    (e : StackOver.Hom (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action))
      (stackActionQuotient Tgrp U.stack U.action))
    (he : e.left.IsFiberwiseEquiv)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.left.vcomp (equivariantQuotientMap U Z f))
      (b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left)
    (J : ClosedSubstack (stackActionQuotient Tgrp U.stack U.action).X)
    (V : AffineEquivariantDMStack k r) (hV : Nonempty (GeometricPoint V.toStackOver.X))
    (hX : IsSeparatedDMFiniteType (stackActionQuotient Tgrp V.stack V.action))
    (hY : IsSeparatedDMFiniteType (stackActionQuotient Tgrp U.stack U.action))
    (j : V.action.action ⟶ U.action.action)
    (hj : IsProperMorphismDMStacks V.isDM U.isDM
      (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j))
    (hp : IsProperMorphismDMStacks hX hY
      (stackActionQuotientMap Tgrp V.stack U.stack V.action U.action j))
    (hx : chowProperPushforward k (i + b.pair.dimension - r) hX hY
        (stackActionQuotientMap Tgrp V.stack U.stack V.action U.action j) hp
        (closedSubstackFundamentalChowClass _ hX (ClosedSubstack.top _) (i + b.pair.dimension - r)) =
      closedSubstackFundamentalChowClass _ hY J (i + b.pair.dimension - r)) :
    equivariantChowFlatPullback U Z f hf b.pair.dimension hd i
      ((equivariantChowEval Z i hZ b).symm
        (closedSubstackFundamentalChowClass _ ((Z.comparisons i).mixedDM b)
          (J.inverseImage e.left) (i + b.pair.dimension - r))) =
    equivariantChowPushforward V U j hj (i + b.pair.dimension)
      (equivariantChowFundamentalClass V (i + b.pair.dimension) hV) := by
  let l := i + (b.pair.dimension : ℤ)
  let m := (max (Z.toStackOver.chowDimension - i)
    (max (U.toStackOver.chowDimension - l) (V.toStackOver.chowDimension - l))).toNat + 1
  let a := mkStandardStablePair (k := k) (r := r) i Z.toStackOver.chowDimension m
    (by unfold m; omega)
  have ha : U.toStackOver.chowDimension - l < (a.codim : ℤ) := by
    change _ < (m : ℤ)
    unfold m
    omega
  let c : EdidinGrahamStablePair (K := k) r l U.toStackOver.chowDimension :=
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
  have hc : 0 < c.codim := show 0 < m from Nat.succ_pos _
  have hv : V.toStackOver.chowDimension - l < (c.codim : ℤ) := by
    change _ < (m : ℤ)
    unfold m
    omega
  apply (equivariantChowEval U l hU c).injective
  exact (equivariantChowFlatPullback_mixed_fundamental_eval U Z hU hZ i b f hf hd e he cell
    J a ha).trans (equivariantChowPushforward_top_eval_of_quotient V U hV hU hX hY j hj hp
      J l hx c hc hv).symm

end HodgeAtoms.Stack
