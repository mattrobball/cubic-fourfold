module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.commonMixedMap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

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

private theorem rationalChowFlatPullback_reindex_apply {X Y : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (p : StackOver.Hom X Y) (hp : IsFlatMorphismDMStacks p.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks p.left n) {a b : ℤ} (e : a = b)
    (z : rationalChowGroup Y.X a) :
    rationalChowFlatPullback hX hY p hp n hn b (rationalChowReindex e z) =
      rationalChowReindex (congrArg (· + (n : ℤ)) e)
        (rationalChowFlatPullback hX hY p hp n hn a z) := by
  subst e
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl]

theorem rationalChowFlatPullback_square_comm {A B C D : StackOver S}
    (hA : IsSeparatedDMFiniteType A) (hB : IsSeparatedDMFiniteType B)
    (hC : IsSeparatedDMFiniteType C) (hD : IsSeparatedDMFiniteType D)
    (top : StackOver.Hom A B) (left : StackOver.Hom A C)
    (right : StackOver.Hom B D) (bottom : StackOver.Hom C D)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := A.X.toSchPseudofunctor) (G := D.X.toSchPseudofunctor))
      (top.left ≫ right.left) (left.left ≫ bottom.left))
    (s d : ℕ)
    (htopFlat : IsFlatMorphismDMStacks top.left)
    (htopDim : IsPureRelativeDimensionDMStacks top.left s)
    (hrightFlat : IsFlatMorphismDMStacks right.left)
    (hrightDim : IsPureRelativeDimensionDMStacks right.left d)
    (hleftFlat : IsFlatMorphismDMStacks left.left)
    (hleftDim : IsPureRelativeDimensionDMStacks left.left d)
    (hbottomFlat : IsFlatMorphismDMStacks bottom.left)
    (hbottomDim : IsPureRelativeDimensionDMStacks bottom.left s)
    (m : ℤ) (y : rationalChowGroup D.X m) :
    rationalChowFlatPullback hA hB top htopFlat s htopDim (m + (d : ℤ))
        (rationalChowFlatPullback hB hD right hrightFlat d hrightDim m y) =
      rationalChowReindex (X := A.X)
        (show (m + (s : ℤ)) + (d : ℤ) = (m + (d : ℤ)) + (s : ℤ) by omega)
        (rationalChowFlatPullback hA hC left hleftFlat d hleftDim (m + (s : ℤ))
          (rationalChowFlatPullback hC hD bottom hbottomFlat s hbottomDim m y)) := by
  classical
  let tr : StackOver.Hom A D :=
    Over.homMk (top.left ≫ right.left) (by rw [Category.assoc, Over.w right, Over.w top])
  let lb : StackOver.Hom A D :=
    Over.homMk (left.left ≫ bottom.left) (by rw [Category.assoc, Over.w bottom, Over.w left])
  obtain ⟨htrFlat, htrDim, htrComp⟩ :=
    rationalChowFlatPullback_comp hA hB hD top right htopFlat hrightFlat s d htopDim hrightDim m
  obtain ⟨hlbFlat, hlbDim, hlbComp⟩ :=
    rationalChowFlatPullback_comp hA hC hD left bottom hleftFlat hbottomFlat d s hleftDim hbottomDim m
  let e₁ : m + ((d + s : ℕ) : ℤ) = (m + (d : ℤ)) + (s : ℤ) := by omega
  let e₂ : m + ((s + d : ℕ) : ℤ) = (m + (s : ℤ)) + (d : ℤ) := by omega
  let e₃ : m + ((s + d : ℕ) : ℤ) = m + ((d + s : ℕ) : ℤ) := by omega
  let ecomm : (m + (s : ℤ)) + (d : ℤ) = (m + (d : ℤ)) + (s : ℤ) := by omega
  have htrComp' : ∀ z : rationalChowGroup D.X m,
      rationalChowReindex (X := A.X) e₁
        (rationalChowFlatPullback hA hD tr htrFlat (d + s) htrDim m z) =
      rationalChowFlatPullback hA hB top htopFlat s htopDim (m + (d : ℤ))
        (rationalChowFlatPullback hB hD right hrightFlat d hrightDim m z) := htrComp
  have hlbComp' : ∀ z : rationalChowGroup D.X m,
      rationalChowReindex (X := A.X) e₂
        (rationalChowFlatPullback hA hD lb hlbFlat (s + d) hlbDim m z) =
      rationalChowFlatPullback hA hC left hleftFlat d hleftDim (m + (s : ℤ))
        (rationalChowFlatPullback hC hD bottom hbottomFlat s hbottomDim m z) := hlbComp
  have hlbDim' : IsPureRelativeDimensionDMStacks lb.left (d + s) :=
    (Nat.add_comm s d) ▸ hlbDim
  have hdimTrans : rationalChowReindex (X := A.X) e₃
      (rationalChowFlatPullback hA hD lb hlbFlat (s + d) hlbDim m y) =
      rationalChowFlatPullback hA hD lb hlbFlat (d + s) hlbDim' m y :=
    rationalChowFlatPullback_dimension_transport hA hD lb hlbFlat (Nat.add_comm s d)
      hlbDim hlbDim' m y
  have hiso : rationalChowFlatPullback hA hD tr htrFlat (d + s) htrDim m y =
      rationalChowFlatPullback hA hD lb hlbFlat (d + s) hlbDim' m y :=
    LinearMap.congr_fun
      (dmFlatPullbackIsoInvariance hA hD tr lb cell htrFlat hlbFlat (d + s) htrDim hlbDim' m) y
  calc
    rationalChowFlatPullback hA hB top htopFlat s htopDim (m + (d : ℤ))
        (rationalChowFlatPullback hB hD right hrightFlat d hrightDim m y)
      = rationalChowReindex (X := A.X) e₁
          (rationalChowFlatPullback hA hD tr htrFlat (d + s) htrDim m y) :=
            (htrComp' y).symm
    _ = rationalChowReindex (X := A.X) e₁
          (rationalChowFlatPullback hA hD lb hlbFlat (d + s) hlbDim' m y) := by
            rw [hiso]
    _ = rationalChowReindex (X := A.X) e₁
          (rationalChowReindex (X := A.X) e₃
            (rationalChowFlatPullback hA hD lb hlbFlat (s + d) hlbDim m y)) := by
            rw [hdimTrans]
    _ = rationalChowReindex (X := A.X) (e₃.trans e₁)
          (rationalChowFlatPullback hA hD lb hlbFlat (s + d) hlbDim m y) :=
            rationalChowReindex_trans e₃ e₁ _
    _ = rationalChowReindex (X := A.X) (e₂.trans ecomm)
          (rationalChowFlatPullback hA hD lb hlbFlat (s + d) hlbDim m y) := rfl
    _ = rationalChowReindex (X := A.X) ecomm
          (rationalChowReindex (X := A.X) e₂
            (rationalChowFlatPullback hA hD lb hlbFlat (s + d) hlbDim m y)) :=
            (rationalChowReindex_trans e₂ ecomm _).symm
    _ = rationalChowReindex (X := A.X) ecomm
          (rationalChowFlatPullback hA hC left hleftFlat d hleftDim (m + (s : ℤ))
            (rationalChowFlatPullback hC hD bottom hbottomFlat s hbottomDim m y)) := by
            rw [hlbComp' y]

/-- For a nonempty equivariant flat map of pure relative dimension `d` between stacks for the
split torus of rank `r` over a field `k`, the equivariant flat pullback
`A_i^T(Y) →ₗ[ℚ] A_{i+d}^T(Z)` is independent of the choice of Edidin–Graham good pair. For
each pair stable for `Y` in degree `i` and `Z` in degree `i + d` (the inequalities are
`Y.toStackOver.chowDimension - i < aY.codim` and `Z.toStackOver.chowDimension - (i + d) < aY.codim`), this map equals evaluation on the
mixed spaces, rational Chow flat pullback in degree `i + aY.pair.dimension - r`, reindexing
by `d`, and inverse evaluation for `Z` in degree `i + d`. -/
theorem equivariantChowFlatPullback_atAnyStablePair (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hflat : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left)
    (d : ℕ)
    (hdim : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left d)
    (i : ℤ)
    (hY : Nonempty (GeometricPoint Y.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    (stable : Z.toStackOver.chowDimension - (i + (d : ℤ)) < (aY.codim : ℤ)) :
    equivariantChowFlatPullback Z Y f hflat d hdim i =
      equivariantChowFlatPullbackAtStablePair Z Y f hflat d hdim i hY hZ aY stable := by
  classical
  obtain ⟨aY0, stableA, hEq⟩ :=
    equivariantChowFlatPullback_exists_stablePair Z Y f hflat d hdim i hY hZ
  rw [hEq]
  apply LinearMap.ext
  intro y
  let bY0 := aY
  let stableB := stable
  let qZ := stackActionQuotientForget Tgrp Z.stack Z.action
  let qY := stackActionQuotientForget Tgrp Y.stack Y.action
  let aZ0 : EdidinGrahamStablePair (K := k) r (i + (d : ℤ)) Z.toStackOver.chowDimension :=
    ⟨aY0.codim, stableA, aY0.pair, aY0.classifying, aY0.classifies⟩
  let bZ0 : EdidinGrahamStablePair (K := k) r (i + (d : ℤ)) Z.toStackOver.chowDimension :=
    ⟨bY0.codim, stableB, bY0.pair, bY0.classifying, bY0.classifies⟩
  let pa : StackOver.Hom (aZ0.mixed qZ) (aY0.mixed qY) :=
    stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aY0.classifying Y.stack Y.action f
  let pb : StackOver.Hom (bZ0.mixed qZ) (bY0.mixed qY) :=
    stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action bY0.classifying Y.stack Y.action f
  obtain ⟨hpaFlat, hpaDim⟩ :=
    (equivariantChow_mixedFunctoriality aY0.pair aY0.classifying aY0.classifies
      Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.2.1 d hflat hdim
  obtain ⟨hpbFlat, hpbDim⟩ :=
    (equivariantChow_mixedFunctoriality bY0.pair bY0.classifying bY0.classifies
      Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.2.1 d hflat hdim
  let hZcomp := Z.comparisons (i + (d : ℤ))
  let hYcomp := Y.comparisons i
  have hsqA : IsTwoCartesian (aZ0.toQuotient qZ).left pa.left
      (equivariantQuotientMap Z Y f) (aY0.toQuotient qY).left :=
    mixedQuotientMap_isTwoCartesian Z Y f aY0
  have hsqB : IsTwoCartesian (bZ0.toQuotient qZ).left pb.left
      (equivariantQuotientMap Z Y f) (bY0.toQuotient qY).left :=
    mixedQuotientMap_isTwoCartesian Z Y f bY0
  obtain ⟨ca, hca⟩ := hsqA.exists_lift_isEquivalence
  obtain ⟨cb, hcb⟩ := hsqB.exists_lift_isEquivalence
  obtain ⟨L, sF, sF', -, -, h1, -, -⟩ :=
    exists_commonMixedMap (aZ0.toQuotient qZ) (bZ0.toQuotient qZ)
      (aY0.toQuotient qY) (bY0.toQuotient qY)
      (equivariantQuotientMap Z Y f) pa pb ca cb hca hcb
  have hcartA : IsTwoCartesian (aZ0.commonFst bZ0 qZ).left L.left pa.left
      (aY0.commonFst bY0 qY).left :=
    isTwoCartesian_of_lift_isEquivalence (aZ0.commonFst bZ0 qZ).left L.left pa.left
      (aY0.commonFst bY0 qY).left sF h1
  obtain ⟨hLFlat, hLDim⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left hcartA hpaFlat hpaDim
  let za := equivariantChowFlatPullbackAtStablePair Z Y f hflat d hdim i hY hZ aY0 stableA y
  let zb := equivariantChowFlatPullbackAtStablePair Z Y f hflat d hdim i hY hZ bY0 stableB y
  change za = zb
  apply (equivariantChowEval Z (i + (d : ℤ)) hZ aZ0).injective
  have hfstInj : Function.Injective (hZcomp.fstPullback aZ0 bZ0) := by
    obtain ⟨hfst, _⟩ := egPairPullbacksBijective r Z.stack Z.action Z.isDM (i + (d : ℤ))
      hZcomp hZ
    exact (hfst aZ0 bZ0).injective
  apply hfstInj
  have hcompatY : hYcomp.fstPullback aY0 bY0 (equivariantChowEval Y i hY aY0 y) =
      hYcomp.sndPullback aY0 bY0 (equivariantChowEval Y i hY bY0 y) := by
    have hy : y.val ∈ edidinGrahamEquivariantChowGroup hYcomp :=
      (equivariantChowGroup_eq_of_nonempty Y i hY).le y.property
    exact hy aY0 bY0
  have hcompatZb : hZcomp.fstPullback aZ0 bZ0
        (equivariantChowEval Z (i + (d : ℤ)) hZ aZ0 zb) =
      hZcomp.sndPullback aZ0 bZ0
        (equivariantChowEval Z (i + (d : ℤ)) hZ bZ0 zb) := by
    have hz : zb.val ∈ edidinGrahamEquivariantChowGroup hZcomp :=
      (equivariantChowGroup_eq_of_nonempty Z (i + (d : ℤ)) hZ).le zb.property
    exact hz aZ0 bZ0
  let hdegA : i + (aY0.pair.dimension : ℤ) - (r : ℤ) + (d : ℤ) =
      i + (d : ℤ) + (aY0.pair.dimension : ℤ) - (r : ℤ) := by ring
  let hdegB : i + (bY0.pair.dimension : ℤ) - (r : ℤ) + (d : ℤ) =
      i + (d : ℤ) + (bY0.pair.dimension : ℤ) - (r : ℤ) := by ring
  have hevalA : equivariantChowEval Z (i + (d : ℤ)) hZ aZ0 za =
      rationalChowReindex hdegA
        (rationalChowFlatPullback (hZcomp.mixedDM aZ0) (hYcomp.mixedDM aY0) pa hpaFlat d hpaDim
          (i + aY0.pair.dimension - r) (equivariantChowEval Y i hY aY0 y)) :=
    equivariantChowFlatPullbackAtStablePair_eval Z Y f hflat d hdim i hY hZ aY0 stableA
      (hZcomp.mixedDM aZ0) (hYcomp.mixedDM aY0) hpaFlat hpaDim y
  have hevalB : equivariantChowEval Z (i + (d : ℤ)) hZ bZ0 zb =
      rationalChowReindex hdegB
        (rationalChowFlatPullback (hZcomp.mixedDM bZ0) (hYcomp.mixedDM bY0) pb hpbFlat d hpbDim
          (i + bY0.pair.dimension - r) (equivariantChowEval Y i hY bY0 y)) :=
    equivariantChowFlatPullbackAtStablePair_eval Z Y f hflat d hdim i hY hZ bY0 stableB
      (hZcomp.mixedDM bZ0) (hYcomp.mixedDM bY0) hpbFlat hpbDim y
  let eswapY : i + (bY0.pair.dimension : ℤ) - (r : ℤ) + (aY0.pair.dimension : ℤ) =
      i + (aY0.pair.dimension : ℤ) - (r : ℤ) + (bY0.pair.dimension : ℤ) := by ring
  let eswapZ : i + (d : ℤ) + (bY0.pair.dimension : ℤ) - (r : ℤ) + (aY0.pair.dimension : ℤ) =
      i + (d : ℤ) + (aY0.pair.dimension : ℤ) - (r : ℤ) + (bY0.pair.dimension : ℤ) := by ring
  let eTot : i + (bY0.pair.dimension : ℤ) - (r : ℤ) + (aY0.pair.dimension : ℤ) + (d : ℤ) =
      i + (d : ℤ) + (aY0.pair.dimension : ℤ) - (r : ℤ) + (bY0.pair.dimension : ℤ) := by ring
  have hLHS :
      hZcomp.fstPullback aZ0 bZ0 (equivariantChowEval Z (i + (d : ℤ)) hZ aZ0 za) =
        rationalChowReindex (X := (aZ0.common bZ0 qZ).X) eTot
          (rationalChowFlatPullback (hZcomp.comparisonDM aZ0 bZ0)
              (hYcomp.comparisonDM aY0 bY0) L hLFlat d hLDim
              (i + (bY0.pair.dimension : ℤ) - (r : ℤ) + (aY0.pair.dimension : ℤ))
              (rationalChowFlatPullback (hYcomp.comparisonDM aY0 bY0) (hYcomp.mixedDM bY0)
                (aY0.commonSnd bY0 qY) (hYcomp.sndFlat aY0 bY0) (aY0.pair.dimension)
                (hYcomp.sndDim aY0 bY0) (i + (bY0.pair.dimension : ℤ) - (r : ℤ))
                (equivariantChowEval Y i hY bY0 y))) := by
    rw [hevalA, hZcomp.fstPullback_def aZ0 bZ0]
    rw [rationalChowFlatPullback_reindex_apply (hZcomp.comparisonDM aZ0 bZ0)
      (hZcomp.mixedDM aZ0) (aZ0.commonFst bZ0 qZ) (hZcomp.fstFlat aZ0 bZ0)
      (bZ0.pair.dimension) (hZcomp.fstDim aZ0 bZ0) hdegA]
    rw [rationalChowFlatPullback_square_comm
      (hZcomp.comparisonDM aZ0 bZ0) (hZcomp.mixedDM aZ0)
      (hYcomp.comparisonDM aY0 bY0) (hYcomp.mixedDM aY0)
      (aZ0.commonFst bZ0 qZ) L pa (aY0.commonFst bY0 qY) sF
      (bY0.pair.dimension) d
      (hZcomp.fstFlat aZ0 bZ0) (hZcomp.fstDim aZ0 bZ0)
      hpaFlat hpaDim hLFlat hLDim
      (hYcomp.fstFlat aY0 bY0) (hYcomp.fstDim aY0 bY0)
      (i + (aY0.pair.dimension : ℤ) - (r : ℤ))
      (equivariantChowEval Y i hY aY0 y)]
    rw [rationalChowReindex_trans]
    rw [← hYcomp.fstPullback_def aY0 bY0]
    rw [hcompatY, hYcomp.sndPullback_def aY0 bY0, LinearMap.comp_apply]
    rw [rationalChowFlatPullback_reindex_apply (hZcomp.comparisonDM aZ0 bZ0)
      (hYcomp.comparisonDM aY0 bY0) L hLFlat d hLDim eswapY]
    rw [rationalChowReindex_trans]
  have hRHS :
      hZcomp.fstPullback aZ0 bZ0 (equivariantChowEval Z (i + (d : ℤ)) hZ aZ0 zb) =
        rationalChowReindex (X := (aZ0.common bZ0 qZ).X) eTot
          (rationalChowFlatPullback (hZcomp.comparisonDM aZ0 bZ0)
              (hYcomp.comparisonDM aY0 bY0) L hLFlat d hLDim
              (i + (bY0.pair.dimension : ℤ) - (r : ℤ) + (aY0.pair.dimension : ℤ))
              (rationalChowFlatPullback (hYcomp.comparisonDM aY0 bY0) (hYcomp.mixedDM bY0)
                (aY0.commonSnd bY0 qY) (hYcomp.sndFlat aY0 bY0) (aY0.pair.dimension)
                (hYcomp.sndDim aY0 bY0) (i + (bY0.pair.dimension : ℤ) - (r : ℤ))
                (equivariantChowEval Y i hY bY0 y))) := by
    rw [hcompatZb, hZcomp.sndPullback_def aZ0 bZ0, LinearMap.comp_apply]
    rw [hevalB]
    rw [rationalChowFlatPullback_reindex_apply (hZcomp.comparisonDM aZ0 bZ0)
      (hZcomp.mixedDM bZ0) (aZ0.commonSnd bZ0 qZ) (hZcomp.sndFlat aZ0 bZ0)
      (aY0.pair.dimension) (hZcomp.sndDim aZ0 bZ0) hdegB]
    rw [rationalChowFlatPullback_square_comm
      (hZcomp.comparisonDM aZ0 bZ0) (hZcomp.mixedDM bZ0)
      (hYcomp.comparisonDM aY0 bY0) (hYcomp.mixedDM bY0)
      (aZ0.commonSnd bZ0 qZ) L pb (aY0.commonSnd bY0 qY) sF'
      (aY0.pair.dimension) d
      (hZcomp.sndFlat aZ0 bZ0) (hZcomp.sndDim aZ0 bZ0)
      hpbFlat hpbDim hLFlat hLDim
      (hYcomp.sndFlat aY0 bY0) (hYcomp.sndDim aY0 bY0)
      (i + (bY0.pair.dimension : ℤ) - (r : ℤ))
      (equivariantChowEval Y i hY bY0 y)]
    rw [rationalChowReindex_trans]
    rw [rationalChowReindex_trans]
  exact hLHS.trans hRHS.symm

end HodgeAtoms.Stack
