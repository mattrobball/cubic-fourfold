module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Evaluation of the equivariant proper pushforward at a stable pair is ordinary proper
pushforward along the induced mixed-space map of the evaluation at the source pair. -/
theorem equivariantChowPushforwardAtStablePair_eval (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f)) (i : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hY : Nonempty (GeometricPoint Y.toStackOver.X))
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : Y.toStackOver.chowDimension - i < (aZ.codim : ℤ))
    (hMZ : IsSeparatedDMFiniteType (aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)))
    (hMY : IsSeparatedDMFiniteType
      ((⟨aZ.codim, stable, aZ.pair, aZ.classifying, aZ.classifies⟩ :
        EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension).mixed
        (stackActionQuotientForget Tgrp Y.stack Y.action)))
    (hm : IsProperMorphismDMStacks hMZ hMY
      (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aZ.classifying Y.stack Y.action f))
    (x : EquivariantChowGroup Z i) :
    equivariantChowEval Y i hY ⟨aZ.codim, stable, aZ.pair, aZ.classifying, aZ.classifies⟩
        (equivariantChowPushforwardAtStablePair Z Y f hf i hZ hY aZ stable x) =
      chowProperPushforward k (i + aZ.pair.dimension - r) hMZ hMY
        (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aZ.classifying Y.stack Y.action f)
        hm (equivariantChowEval Z i hZ aZ x) := by
  unfold equivariantChowPushforwardAtStablePair
  simp

/-- Equivariant pushforward to a stack without geometric points is zero. -/
theorem equivariantChowPushforward_eq_zero_of_target_empty
    (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f))
    (i : ℤ) (hY : ¬ Nonempty (GeometricPoint Y.toStackOver.X)) :
    equivariantChowPushforward Z Y f hf i = 0 := by
  unfold equivariantChowPushforward
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  · simp only [hZ, ↓reduceDIte]
    rw [dite_eq_right (fun h => absurd h hY)]
  · simp only [hZ, ↓reduceDIte]

end HodgeAtoms.Stack
