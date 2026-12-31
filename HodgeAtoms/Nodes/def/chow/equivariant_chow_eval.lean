module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Submodule.Equiv
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_evaluation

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
local notation "BT" => quotientStackOver T Point
local notation "hB" q => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))

/-- In the stable range, projection of an equivariant Chow family to any mixed stage
is bijective. Apply the Edidin–Graham evaluation theorem to the chosen comparison data. -/
@[blueprint "equivariant_chow_eval"]
theorem equivariantChowEval_bijective (X : AffineEquivariantDMStack k r) (i : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension) :
    Function.Bijective (fun (x : EquivariantChowGroup X i) => x.val a) := by
  rw [equivariantChowGroup_eq_of_nonempty X i hX]
  obtain ⟨h, hh⟩ := equivariantChow_stableEvaluation r X.stack X.action X.isDM i
  obtain ⟨hf, hg, ht⟩ := hh hX
  exact edidinGrahamEquivariantChow_evaluation_bijective h hf hg ht a

/-- The rational linear evaluation isomorphism for any stable good pair of a nonempty stack. -/
def equivariantChowEval (X : AffineEquivariantDMStack k r) (i : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension) :
    EquivariantChowGroup X i ≃ₗ[ℚ]
      rationalChowGroup (a.mixed (stackActionQuotientForget _ X.stack X.action)).X (i + a.pair.dimension - r) :=
  LinearEquiv.ofBijective
    { toFun := fun x => x.val a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (equivariantChowEval_bijective X i hX a)

end HodgeAtoms.Stack
