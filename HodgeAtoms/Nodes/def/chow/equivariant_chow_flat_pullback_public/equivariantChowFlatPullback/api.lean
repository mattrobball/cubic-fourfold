module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Evaluation of the equivariant flat pullback at a stable pair is, up to reindexing,
ordinary flat pullback along the induced mixed-space map of the evaluation at the target
pair. -/
theorem equivariantChowFlatPullbackAtStablePair_eval (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hflat : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left) (d : ℕ)
    (hdim : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left d) (i : ℤ)
    (hY : Nonempty (GeometricPoint Y.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
    (stable : Z.toStackOver.chowDimension - (i + (d : ℤ)) < (aY.codim : ℤ))
    (hMZ : IsSeparatedDMFiniteType
      ((⟨aY.codim, stable, aY.pair, aY.classifying, aY.classifies⟩ :
        EdidinGrahamStablePair (K := k) r (i + (d : ℤ)) Z.toStackOver.chowDimension).mixed
        (stackActionQuotientForget Tgrp Z.stack Z.action)))
    (hMY : IsSeparatedDMFiniteType (aY.mixed (stackActionQuotientForget Tgrp Y.stack Y.action)))
    (hflatm : IsFlatMorphismDMStacks
      (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aY.classifying Y.stack Y.action
        f).left)
    (hpdimm : IsPureRelativeDimensionDMStacks
      (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aY.classifying Y.stack Y.action
        f).left d)
    (y : EquivariantChowGroup Y i) :
    equivariantChowEval Z (i + (d : ℤ)) hZ ⟨aY.codim, stable, aY.pair, aY.classifying, aY.classifies⟩
        (equivariantChowFlatPullbackAtStablePair Z Y f hflat d hdim i hY hZ aY stable y) =
      rationalChowReindex
        (show i + (aY.pair.dimension : ℤ) - (r : ℤ) + (d : ℤ) =
          i + (d : ℤ) + (aY.pair.dimension : ℤ) - (r : ℤ) by ring)
        (rationalChowFlatPullback hMZ hMY
          (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aY.classifying Y.stack Y.action f)
          hflatm d hpdimm (i + aY.pair.dimension - r) (equivariantChowEval Y i hY aY y)) := by
  unfold equivariantChowFlatPullbackAtStablePair
  simp

/-- For nonempty stacks, the equivariant flat pullback equals the flat pullback computed
at some common stable Edidin–Graham pair. -/
theorem equivariantChowFlatPullback_exists_stablePair (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hflat : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left)
    (d : ℕ)
    (hdim : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left d)
    (i : ℤ)
    (hY : Nonempty (GeometricPoint Y.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) :
    ∃ (aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension)
      (stable : Z.toStackOver.chowDimension - (i + (d : ℤ)) < (aY.codim : ℤ)),
      equivariantChowFlatPullback Z Y f hflat d hdim i =
        equivariantChowFlatPullbackAtStablePair Z Y f hflat d hdim i hY hZ aY stable := by
  unfold equivariantChowFlatPullback
  rw [dite_eq_left hZ, dite_eq_left hY]
  exact ⟨_, _, rfl⟩

end HodgeAtoms.Stack
