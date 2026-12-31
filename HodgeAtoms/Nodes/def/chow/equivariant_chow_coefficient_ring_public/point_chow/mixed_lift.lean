module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.cartesian_fundamental
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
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

/-- Pullback to an equivariant presentation of a mixed space sends the
inverse evaluation of a substack class to the class of its inverse image
at every common stable approximation. -/
theorem equivariantChowFlatPullback_mixed_fundamental_eval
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
    (a : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (ha : U.toStackOver.chowDimension - (i + (b.pair.dimension : ℤ)) < (a.codim : ℤ)) :
    let c : EdidinGrahamStablePair (K := k) r (i + b.pair.dimension) U.toStackOver.chowDimension :=
      ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
    let qU := stackActionQuotientForget Tgrp U.stack U.action
    let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
    equivariantChowEval U (i + b.pair.dimension) hU c
      (equivariantChowFlatPullback U Z f hf b.pair.dimension hd i
        ((equivariantChowEval Z i hZ b).symm (closedSubstackFundamentalChowClass
          (b.mixed qZ) ((Z.comparisons i).mixedDM b) (J.inverseImage e.left)
          (i + b.pair.dimension - r)))) =
      closedSubstackFundamentalChowClass (c.mixed qU)
        ((U.comparisons (i + b.pair.dimension)).mixedDM c)
        (J.inverseImage (c.toQuotient qU).left)
        (i + b.pair.dimension + a.pair.dimension - r) := by
  let d := b.pair.dimension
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
  let z := closedSubstackFundamentalChowClass (b.mixed qZ) (C.mixedDM b)
    (J.inverseImage e.left) (i + d - r)
  let y := (equivariantChowEval Z i hZ b).symm z
  have hy : y.val ∈ edidinGrahamEquivariantChowGroup C :=
    (equivariantChowGroup_eq_of_nonempty Z i hZ).le y.property
  have h : C.fstPullback a b (equivariantChowEval Z i hZ a y) =
      C.sndPullback a b z := (show C.fstPullback a b (equivariantChowEval Z i hZ a y) =
        C.sndPullback a b (equivariantChowEval Z i hZ b y) from hy a b).trans
          (congrArg (C.sndPullback a b) ((equivariantChowEval Z i hZ b).apply_symm_apply z))
  rw [C.fstPullback_def, C.sndPullback_def, LinearMap.comp_apply] at h
  unfold z at h
  rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass
    (C.comparisonDM a b) (C.mixedDM b) (a.commonSnd b qZ) (C.sndFlat a b)
    (C.sndDim a b) (J.inverseImage e.left)] at h
  have hc := h.trans (closedSubstackFundamentalChowClass_reindex
    (X := a.common b qZ) (C.comparisonDM a b)
    ((J.inverseImage e.left).inverseImage (a.commonSnd b qZ).left)
    (by omega : i + (d : ℤ) - r + a.pair.dimension = i + a.pair.dimension - r + d))
  have hi := flatPullback_fundamental_of_equivalent_base_change
    (C.comparisonDM a b) hUc (C.mixedDM a) (a.commonFst b qZ) m
    (a.commonSnd b qZ).left (c.toQuotient qU).left (b.toQuotient qZ).left
    (equivariantQuotientMap U Z f) (a.toQuotient qZ).left hcommon
    (mixedQuotientMap_isTwoCartesian U Z f a) e.left he cell
    (C.fstFlat a b) hm d (C.fstDim a b) hmd (i + a.pair.dimension - r)
    J _ hc
  dsimp only
  rw [equivariantChowFlatPullback_atAnyStablePair U Z f hf d hd i hZ hU a ha,
    equivariantChowFlatPullbackAtStablePair_eval U Z f hf d hd i hZ hU a ha hUc
      (C.mixedDM a) hm hmd]
  have he : i + (a.pair.dimension : ℤ) - r + d = i + d + a.pair.dimension - r := by omega
  exact (congrArg (rationalChowReindex he) hi).trans
    (closedSubstackFundamentalChowClass_reindex (X := c.mixed qU) hUc
      (J.inverseImage (c.toQuotient qU).left) he)

end HodgeAtoms.Stack
