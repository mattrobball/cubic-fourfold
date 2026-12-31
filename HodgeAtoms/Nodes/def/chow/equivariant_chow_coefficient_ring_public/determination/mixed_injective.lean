module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.cartesian_injective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Pullback is injective if the induced morphism of quotients presents the
projection from a mixed space in the stable range. -/
theorem equivariantChowFlatPullback_injective_of_mixed_quotient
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
      (b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left) :
    Function.Injective (equivariantChowFlatPullback U Z f hf b.pair.dimension hd i) := by
  let d := b.pair.dimension
  obtain ⟨a, ha, h⟩ := equivariantChowFlatPullback_exists_stablePair U Z f hf d hd i hZ hU
  let c : EdidinGrahamStablePair (K := k) r (i + d) U.toStackOver.chowDimension :=
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
  let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
  let qU := stackActionQuotientForget Tgrp U.stack U.action
  let m : StackOver.Hom (c.mixed qU) (a.mixed qZ) :=
    stackActionMixedQuotientMapAlong Tgrp U.stack U.action a.classifying Z.stack Z.action f
  obtain ⟨hm, hmd⟩ := (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
    U.stack Z.stack U.action Z.action U.isDM Z.isDM f).2.2.2.2.1 d hf hd
  let C := Z.comparisons i
  have hUc := (U.comparisons (i + d)).mixedDM c
  have hcommon : IsTwoCartesian (a.commonSnd b qZ).left (a.commonFst b qZ).left
      (b.toQuotient qZ).left (a.toQuotient qZ).left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian
      (a.toQuotient qZ).left (b.toQuotient qZ).left)
  have hi := flatPullback_injective_of_equivalent_base_change
    (C.comparisonDM a b) hUc (C.mixedDM a) (a.commonFst b qZ) m
    (a.commonSnd b qZ).left (c.toQuotient qU).left (b.toQuotient qZ).left
    (equivariantQuotientMap U Z f) (a.toQuotient qZ).left hcommon
    (mixedQuotientMap_isTwoCartesian U Z f a) e.left he cell
    (C.fstFlat a b) hm d (C.fstDim a b) hmd (i + a.pair.dimension - r)
    ((egPairPullbacksBijective r Z.stack Z.action Z.isDM i C hZ).1 a b).1
  have reindex {X : StackInGroupoids.{u}} {j l : ℤ} (w : j = l) :
      Function.Injective (rationalChowReindex (X := X) w) := by
    subst l
    exact Function.injective_id
  rw [h]
  intro x y hxy
  have heval := congrArg (equivariantChowEval U (i + d) hU c) hxy
  rw [equivariantChowFlatPullbackAtStablePair_eval U Z f hf d hd i hZ hU a ha hUc
      (C.mixedDM a) hm hmd,
    equivariantChowFlatPullbackAtStablePair_eval U Z f hf d hd i hZ hU a ha hUc
      (C.mixedDM a) hm hmd] at heval
  exact (equivariantChowEval Z i hZ a).injective (hi (reindex _ heval))

end HodgeAtoms.Stack
