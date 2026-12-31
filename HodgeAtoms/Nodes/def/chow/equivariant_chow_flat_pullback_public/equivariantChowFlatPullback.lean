module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality

public noncomputable section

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

/-- For a nonempty flat equivariant map of pure relative dimension `d`, the equivariant Chow
flat pullback at a common good pair is obtained by evaluating on the mixed spaces, applying
rational Chow flat pullback in degree `i + aY.pair.dimension - r`, reindexing by `d`, and
applying the inverse evaluation for the target degree. -/
def equivariantChowFlatPullbackAtStablePair (Z Y : AffineEquivariantDMStack k r)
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
    EquivariantChowGroup Y i →ₗ[ℚ] EquivariantChowGroup Z (i + (d : ℤ)) := by
  let aZ : EdidinGrahamStablePair (K := k) r (i + (d : ℤ)) Z.toStackOver.chowDimension :=
    ⟨aY.codim, stable, aY.pair, aY.classifying, aY.classifies⟩
  have hdeg : i + aY.pair.dimension - r + (d : ℤ) = i + (d : ℤ) + aZ.pair.dimension - r := by
    change _ = i + (d : ℤ) + (aY.pair.dimension : ℤ) - (r : ℤ)
    ring
  let MZ := aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)
  let MY := aY.mixed (stackActionQuotientForget Tgrp Y.stack Y.action)
  let pullAlong (m : StackOver.Hom MZ MY)
      (hMixed : IsSeparatedDMFiniteType MZ ∧
        IsSeparatedDMFiniteType MY ∧
        IsFlatMorphismDMStacks m.left ∧ IsPureRelativeDimensionDMStacks m.left d) :
      EquivariantChowGroup Y i →ₗ[ℚ] EquivariantChowGroup Z (i + (d : ℤ)) :=
    let pull := rationalChowFlatPullback hMixed.1 hMixed.2.1 m hMixed.2.2.1 d hMixed.2.2.2
      (i + aY.pair.dimension - r)
    (equivariantChowEval Z (i + (d : ℤ)) hZ aZ).symm.toLinearMap.comp
      ((rationalChowReindex hdeg).comp
        (pull.comp (equivariantChowEval Y i hY aY).toLinearMap))
  refine pullAlong
    (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aY.classifying Y.stack Y.action f) ?_
  as_aux_lemma =>
    have h := equivariantChow_mixedFunctoriality aY.pair aY.classifying aY.classifies
      Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f
    exact ⟨h.1, h.2.1, h.2.2.2.2.1 d hflat hdim⟩

/-- Equivariant flat pullback `f^* : A_i^T(Y) →ₗ[ℚ] A_{i+d}^T(Z)` of pure relative dimension `d`
induced on a common stable-range mixed space via `rationalChowFlatPullback` and
`equivariantChowEval`. -/
@[blueprint "equivariant_chow_flat_pullback"]
def equivariantChowFlatPullback (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hflat : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left)
    (d : ℕ)
    (hdim : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left d)
    (i : ℤ) :
    EquivariantChowGroup Y i →ₗ[ℚ] EquivariantChowGroup Z (i + (d : ℤ)) := by
  classical
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  · by_cases hY : Nonempty (GeometricPoint Y.toStackOver.X)
    · let c : ℕ := (max (Y.toStackOver.chowDimension - i) (Z.toStackOver.chowDimension - (i + (d : ℤ))) + 1).toNat
      have hcY : Y.toStackOver.chowDimension - i < (c : ℤ) := by omega
      have hcZ : Z.toStackOver.chowDimension - (i + (d : ℤ)) < (c : ℤ) := by omega
      let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension := mkStandardStablePair i Y.toStackOver.chowDimension c hcY
      exact equivariantChowFlatPullbackAtStablePair Z Y f hflat d hdim i hY hZ aY hcZ
    · exact 0
  · exact 0


end HodgeAtoms.Stack
