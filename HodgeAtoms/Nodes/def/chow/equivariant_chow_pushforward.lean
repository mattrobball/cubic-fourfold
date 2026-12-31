module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_common
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "T" => Grp.X Tgrp



/-- Equivariant proper pushforward on `A_i^T` is evaluation on the mixed space of `Z`,
ordinary proper pushforward along the induced mixed-space morphism, then inverse evaluation on
the mixed space of `Y`, for every Edidin--Graham pair stable for both stacks. -/
theorem equivariantChowPushforward_atAnyStablePair (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f))
    (i : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hY : Nonempty (GeometricPoint Y.toStackOver.X))
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : Y.toStackOver.chowDimension - i < (aZ.codim : ℤ)) :
    equivariantChowPushforward Z Y f hf i =
      equivariantChowPushforwardAtStablePair Z Y f hf i hZ hY aZ stable := by
  classical
  let c : ℕ := (max (Z.toStackOver.chowDimension - i)
    (Y.toStackOver.chowDimension - i) + 1).toNat
  have hcZ : Z.toStackOver.chowDimension - i < (c : ℤ) := by omega
  have hcY : Y.toStackOver.chowDimension - i < (c : ℤ) := by omega
  let aStd : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension :=
    mkStandardStablePair i Z.toStackOver.chowDimension c hcZ
  have stableStd : Y.toStackOver.chowDimension - i < (aStd.codim : ℤ) := by
    change Y.toStackOver.chowDimension - i < (c : ℤ)
    exact hcY
  have hIndep :
      equivariantChowPushforwardAtStablePair Z Y f hf i hZ hY aStd stableStd =
        equivariantChowPushforwardAtStablePair Z Y f hf i hZ hY aZ stable := by
    let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
    let qY := stackActionQuotientForget Tgrp Y.stack Y.action
    let bZ := aZ
    let bY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      ⟨bZ.codim, stable, bZ.pair, bZ.classifying, bZ.classifies⟩
    let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
      ⟨aStd.codim, stableStd, aStd.pair, aStd.classifying, aStd.classifies⟩
    let pa : StackOver.Hom (aStd.mixed qZ) (aY.mixed qY) :=
      stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aStd.classifying
        Y.stack Y.action f
    let pb : StackOver.Hom (bZ.mixed qZ) (bY.mixed qY) :=
      stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action bZ.classifying
        Y.stack Y.action f
    let hpa : IsProperMorphismDMStacks ((Z.comparisons i).mixedDM aStd)
        ((Y.comparisons i).mixedDM aY) pa :=
      (equivariantChow_mixedFunctoriality aStd.pair aStd.classifying aStd.classifies
        Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.1 _ _ hf
    let hpb : IsProperMorphismDMStacks ((Z.comparisons i).mixedDM bZ)
        ((Y.comparisons i).mixedDM bY) pb :=
      (equivariantChow_mixedFunctoriality bZ.pair bZ.classifying bZ.classifies
        Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.1 _ _ hf
    obtain ⟨pAB, hcartA, hcartB, hproperAB⟩ :=
      commonComparison_exists Z Y f hf i aStd bZ stableStd stable
    let pushA := chowProperPushforward k (i + aStd.pair.dimension - r)
      ((Z.comparisons i).mixedDM aStd) ((Y.comparisons i).mixedDM aY) pa hpa
    let pushB := chowProperPushforward k (i + bZ.pair.dimension - r)
      ((Z.comparisons i).mixedDM bZ) ((Y.comparisons i).mixedDM bY) pb hpb
    let pushAB := chowProperPushforward k
      (i + aStd.pair.dimension - r + bZ.pair.dimension)
      ((Z.comparisons i).comparisonDM aStd bZ)
      ((Y.comparisons i).comparisonDM aY bY) pAB hproperAB
    have hbaseA : ∀ z : rationalChowGroup (aStd.mixed qZ).X
        (i + aStd.pair.dimension - r),
        (Y.comparisons i).fstPullback aY bY (pushA z) =
          pushAB ((Z.comparisons i).fstPullback aStd bZ z) :=
      commonComparison_fst_baseChange Z Y f hf i aStd bZ stableStd stable
        pAB hcartA hproperAB
    have hbaseB : ∀ z : rationalChowGroup (bZ.mixed qZ).X
        (i + bZ.pair.dimension - r),
        (Y.comparisons i).sndPullback aY bY (pushB z) =
          pushAB ((Z.comparisons i).sndPullback aStd bZ z) :=
      commonComparison_snd_baseChange Z Y f hf i aStd bZ stableStd stable
        pAB hcartB hproperAB
    apply LinearMap.ext
    intro x
    let ya := equivariantChowPushforwardAtStablePair Z Y f hf i hZ hY aStd stableStd x
    let yb := equivariantChowPushforwardAtStablePair Z Y f hf i hZ hY bZ stable x
    have hcompatX : (Z.comparisons i).fstPullback aStd bZ (x.val aStd) =
        (Z.comparisons i).sndPullback aStd bZ (x.val bZ) := by
      have hx : x.val ∈ edidinGrahamEquivariantChowGroup (Z.comparisons i) :=
        (equivariantChowGroup_eq_of_nonempty Z i hZ).le x.property
      exact hx aStd bZ
    have hcompatYb : (Y.comparisons i).fstPullback aY bY (yb.val aY) =
        (Y.comparisons i).sndPullback aY bY (yb.val bY) := by
      have hy : yb.val ∈ edidinGrahamEquivariantChowGroup (Y.comparisons i) :=
        (equivariantChowGroup_eq_of_nonempty Y i hY).le yb.property
      exact hy aY bY
    have hfstInj : Function.Injective ((Y.comparisons i).fstPullback aY bY) := by
      obtain ⟨hfst, _⟩ := egPairPullbacksBijective r Y.stack Y.action Y.isDM i
        (Y.comparisons i) hY
      exact (hfst aY bY).injective
    apply (equivariantChowEval Y i hY aY).injective
    apply hfstInj
    have hevalA : (equivariantChowEval Y i hY aY) ya =
        pushA ((equivariantChowEval Z i hZ aStd) x) := by
      exact (equivariantChowEval Y i hY aY).apply_symm_apply
        (pushA ((equivariantChowEval Z i hZ aStd) x))
    have hevalB : (equivariantChowEval Y i hY bY) yb =
        pushB ((equivariantChowEval Z i hZ bZ) x) := by
      exact (equivariantChowEval Y i hY bY).apply_symm_apply
        (pushB ((equivariantChowEval Z i hZ bZ) x))
    calc
      (Y.comparisons i).fstPullback aY bY ((equivariantChowEval Y i hY aY) ya) =
          (Y.comparisons i).fstPullback aY bY
            (pushA ((equivariantChowEval Z i hZ aStd) x)) := by
            rw [hevalA]
      _ = pushAB ((Z.comparisons i).fstPullback aStd bZ
            ((equivariantChowEval Z i hZ aStd) x)) :=
        hbaseA _
      _ = pushAB ((Z.comparisons i).sndPullback aStd bZ
            ((equivariantChowEval Z i hZ bZ) x)) :=
        congrArg pushAB hcompatX
      _ = (Y.comparisons i).sndPullback aY bY
          (pushB ((equivariantChowEval Z i hZ bZ) x)) := (hbaseB _).symm
      _ = (Y.comparisons i).sndPullback aY bY
          ((equivariantChowEval Y i hY bY) yb) := by
            rw [← hevalB]
      _ = (Y.comparisons i).fstPullback aY bY
          ((equivariantChowEval Y i hY aY) yb) :=
        hcompatYb.symm
  simpa only [equivariantChowPushforward, dite_eq_left hZ, dite_eq_left hY] using hIndep

end HodgeAtoms.Stack
