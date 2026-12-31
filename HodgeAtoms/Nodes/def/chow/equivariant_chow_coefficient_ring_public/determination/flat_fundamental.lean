module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Flat pullback carries the equivariant fundamental class to the fundamental
class in the degree shifted by the pure relative dimension. -/
theorem equivariantChowFlatPullback_fundamentalClass (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f).left d)
    (i : ℤ) (hY : Nonempty (GeometricPoint Y.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) :
    equivariantChowFlatPullback Z Y f hf d hd i (equivariantChowFundamentalClass Y i hY) =
      equivariantChowFundamentalClass Z (i + d) hZ := by
  obtain ⟨a, ha, h⟩ := equivariantChowFlatPullback_exists_stablePair Z Y f hf d hd i hY hZ
  let b : EdidinGrahamStablePair (K := k) r (i + d) Z.toStackOver.chowDimension :=
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
  let m := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying Y.stack Y.action f
  obtain ⟨hm, hmd⟩ :=
    (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f).2.2.2.2.1 d hf hd
  have hZb := (Z.comparisons (i + d)).mixedDM b
  have hYa := (Y.comparisons i).mixedDM a
  apply (equivariantChowEval Z (i + d) hZ b).injective
  rw [h, equivariantChowFlatPullbackAtStablePair_eval Z Y f hf d hd i hY hZ a ha hZb hYa hm hmd,
    equivariantChowFundamentalClass_eval, equivariantChowFundamentalClass_eval,
    rationalChowFlatPullback_closedSubstackFundamentalChowClass hZb hYa m hm hmd,
    closedSubstackFundamentalChowClass_reindex hZb]
  apply congrArg (fun W => closedSubstackFundamentalChowClass _ hZb W (i + d + b.pair.dimension - r))
  have htop : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      (ClosedSubstack.top B).inverseImage f = ClosedSubstack.top A := by
    intro A B f
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T x
    apply propext
    change ((ClosedSubstack.top B).inverseImage f).objects.prop T x ↔
      (ClosedSubstack.top A).objects.prop T x
    rw [ClosedSubstack.mem_inverseImage_iff]
    simp [ClosedSubstack.top_objects_prop]
  exact htop m.left

end HodgeAtoms.Stack
