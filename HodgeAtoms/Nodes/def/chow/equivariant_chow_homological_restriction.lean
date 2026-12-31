module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.intertwine
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.assembly
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction_reduction.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.uniqueness.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedAssociativity
import Mathlib.Algebra.Module.LinearMap.Rat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Quot" n:max Z:max => stackActionQuotient (Torus n) (Z).stack (Z).action
set_option quotPrecheck false in
local notation "Mixed" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Torus s) (Z).stack (Z).action)
set_option quotPrecheck false in
local notation "Underlying" n:max A:max B:max f:max =>
  (coherentActionUnderlyingMap (Torus n) (A).stack (A).action (B).stack (B).action f).left

/-- Homological restriction is flat pullback to the induction of the restricted
identity test, followed by the inverse stable comparison. -/
theorem equivariantChowHomologicalRestriction_exists
    (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) :
    let Yρ := Y.restrictGroup ρ
    let g := EquivariantChowTest.mk Yρ (𝟙 Yρ.action.action)
    ∃! R : ∀ j : ℤ, EquivariantChowGroup Y j →ₗ[ℚ] EquivariantChowGroup Yρ j,
      ∀ (j : ℤ) (hY : Nonempty (GeometricPoint Yρ.toStackOver.X))
        (a : EdidinGrahamStablePair (K := k) s j Yρ.toStackOver.chowDimension)
        (w : EquivariantChowTest Y) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
        (e : StackOver.Hom (Quot r w.source) (Mixed a Yρ))
        (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
        IsEquivariantChowInducedTest ρ g a w e →
        let F := equivariantChowInducedTestComparison Yρ w.source j a hY hW e he
        ∃ (d : ℕ) (hf : IsFlatMorphismDMStacks (Underlying r w.source Y w.hom))
          (hd : IsPureRelativeDimensionDMStacks (Underlying r w.source Y w.hom) d),
          (d : ℤ) = a.pair.dimension - s + r ∧
          ∀ x : EquivariantChowGroup Y j,
            HEq (F.toFun ((R j).toFun x))
              ((equivariantChowFlatPullback w.source Y w.hom hf d hd j).toFun x) :=
  hr_existsUnique_of_indep ρ Y (fun j hY => hrIndep ρ Y j hY)
    (fun _ _ a w hW e he h => inducedTest_le_dimension ρ Y a w hW e he h)
    fun j hY t => (hrTupleFlat_iff ρ Y j hY t).mpr <| by
      have h := t.dim_cast
      have hd := t.hdeg
      have e : t.dim = t.a.pair.dimension + r - s := by omega
      rw [e]
      exact inducedTest_flat_pure ρ Y t.a t.w t.e t.he t.hind

/-- The degree-preserving homological restriction along a homomorphism of split tori. -/
@[blueprint "equivariant_chow_homological_restriction"]
def equivariantChowHomologicalRestriction
    (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ) :
    EquivariantChowGroup Y j →ₗ[ℚ] EquivariantChowGroup (Y.restrictGroup ρ) j :=
  (equivariantChowHomologicalRestriction_exists ρ Y).exists.choose j


end HodgeAtoms.Stack
