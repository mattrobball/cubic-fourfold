module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism

/-!
# The standard scaling action on the projective line

The construction uses the two standard Proj charts, pulled back to the product with
the rank-one split torus on a singleton index type. The normalized homogeneous
coordinates are `[1:a t]` and `[a⁻¹ s:1]`. Projective space is the existing base change of Proj.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "ℤᵘ" => ULift.{u} ℤ
local notation "𝒜" => homogeneousSubmodule (Fin 2) ℤᵘ
local notation "A" => MvPolynomial (Fin 2) ℤᵘ

local notation "𝒰" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → A) (fun i => isHomogeneous_X _ i) (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) ℤᵘ)).openCover
local notation "q" => (pullback.snd (T).hom (P).hom ≫
  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))
local notation "𝒱" => (𝒰).pullback₁ q






/-- On every pulled-back standard chart, the glued action is its prescribed local map. -/
@[blueprint "def.standard_projective_line_scaling_action.chart_restriction"]
theorem projectiveLineScaling_on_chart (i : Fin 2) :
    (𝒱).f i ≫ (projectiveLineScalingMorphism (k := k) (index := index)).left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
      scalingActionChartMap (k := k) (index := index) i := by
  change (𝒱).f i ≫ pullback.lift ((T ⊗ P).hom)
      (Scheme.Cover.glueMorphisms (𝒱) (scalingActionChartMap (k := k) (index := index)) (scalingActionChartMap_overlap (k := k) (index := index)))
      (terminal.hom_ext _ _) ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) = _
  rw [pullback.lift_snd]
  exact Scheme.Cover.ι_glueMorphisms _ _ _ _


end HodgeAtoms
