module

public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism
import all HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism

public section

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

/-- After projection from the projective-line base change to Proj, the scaling
morphism is the gluing of the affine-chart scaling maps. -/
theorem projectiveLineScalingMorphism_left_snd :
    (projectiveLineScalingMorphism (k := k) (index := index)).left ≫
      pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
    Scheme.Cover.glueMorphisms (𝒱)
      (scalingActionChartMap (k := k) (index := index))
      (scalingActionChartMap_overlap (k := k) (index := index)) := by
  rw [projectiveLineScalingMorphism]
  exact pullback.lift_snd _ _ _

end HodgeAtoms
