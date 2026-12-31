module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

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

/-- For nonempty separated finite-type equivariant DM stacks over a field, define the degree `i`
equivariant proper pushforward at a common Edidin--Graham stable pair by evaluating on the mixed
space of `Z`, applying proper pushforward along the induced mixed morphism in Chow degree
`i + dim(V) - r`, and applying inverse evaluation on the mixed space of `Y`. Here `V` is the
representation of the good pair, so its open quotient has dimension `dim(V) - r`. -/
def equivariantChowPushforwardAtStablePair (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f))
    (i : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hY : Nonempty (GeometricPoint Y.toStackOver.X))
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : Y.toStackOver.chowDimension - i < (aZ.codim : ℤ)) :
    EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup Y i := by
  let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
    ⟨aZ.codim, stable, aZ.pair, aZ.classifying, aZ.classifies⟩
  let MZ := aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)
  let MY := aY.mixed (stackActionQuotientForget Tgrp Y.stack Y.action)
  let pushAlong (m : StackOver.Hom MZ MY)
      (hMixed : IsSeparatedDMFiniteType MZ ∧
        IsSeparatedDMFiniteType MY ∧
        ∀ hMZ hMY, IsProperMorphismDMStacks hMZ hMY m) :
      EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup Y i :=
    let push := chowProperPushforward k (i + aZ.pair.dimension - r)
      hMixed.1 hMixed.2.1 m (hMixed.2.2 hMixed.1 hMixed.2.1)
    let evalZ := (equivariantChowEval Z i hZ aZ).toLinearMap
    let evalYInv := (equivariantChowEval Y i hY aY).symm.toLinearMap
    evalYInv.comp (push.comp evalZ)
  refine pushAlong
    (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aZ.classifying Y.stack Y.action f) ?_
  as_aux_lemma =>
    have h := equivariantChow_mixedFunctoriality aZ.pair aZ.classifying aZ.classifies
      Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM f
    exact ⟨h.1, h.2.1, fun hMZ hMY => h.2.2.2.1 hMZ hMY hf⟩

/-- Let `k` be a field and `T` a split torus of rank `r`. For separated finite-type
Deligne--Mumford stacks `Z` and `Y` over `k` with coherent `T`-actions, this is the
`ℚ`-linear proper pushforward `A_i^T(Z) →ₗ[ℚ] A_i^T(Y)` for a proper equivariant map
`f : Z → Y`, in every integer degree `i`. If either stack is empty, it is the zero map
between the corresponding zero equivariant Chow group and the other group. Otherwise, for a
common Edidin--Graham good pair `(V, U)` of codimension `c` with
`dim(Z) - i < c` and `dim(Y) - i < c`, it is evaluation on the mixed space of `Z`, ordinary
proper pushforward in Chow degree `i + dim(U/T) = i + dim(V) - r` along the induced mixed-space
map, and inverse evaluation on the mixed space of `Y`. This construction is independent of the
choice of common stable pair. -/
@[blueprint "equivariant_chow_pushforward"]
def equivariantChowPushforward (Z Y : AffineEquivariantDMStack k r)
    (f : Z.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Y.stack Y.action f))
    (i : ℤ) :
    EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup Y i := by
  classical
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  · by_cases hY : Nonempty (GeometricPoint Y.toStackOver.X)
    · let c : ℕ := (max (Z.toStackOver.chowDimension - i) (Y.toStackOver.chowDimension - i) + 1).toNat
      have hcZ : Z.toStackOver.chowDimension - i < (c : ℤ) := by omega
      have hcY : Y.toStackOver.chowDimension - i < (c : ℤ) := by omega
      let aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension := mkStandardStablePair i Z.toStackOver.chowDimension c hcZ
      exact equivariantChowPushforwardAtStablePair Z Y f hf i hZ hY aZ hcY
    · exact 0
  · exact 0


end HodgeAtoms.Stack
