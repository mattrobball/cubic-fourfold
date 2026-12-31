module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- The kernel of the zero slice `Y × {0} ⊆ Y × ℙ¹` is an effective Cartier
divisor: it is the pullback of the zero chart divisor on `ℙ¹`. -/
theorem sliceZeroKer_isEffectiveCartier (Y : Over S) :
    (slice[Y, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.IsEffectiveCartier := by
  haveI : IsSeparated (PL).hom :=
    inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  haveI : IsSeparated (pullback.fst Y.hom (PL).hom) := inferInstance
  haveI : IsClosedImmersion (slice[Y, scalingActionEndpoint (B := S) (0 : Fin 2)]).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (sliceEndpointFstSnd Y (0 : Fin 2)).1
  haveI : SmoothOfRelativeDimension 1 (PL).hom :=
    projective_space_smooth_relative_dimension 1
  haveI : SmoothOfRelativeDimension 1 (pullback.fst Y.hom (PL).hom) :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst Y.hom (PL).hom 1
  haveI : SmoothOfRelativeDimension 1
      ((pullback.snd Y.hom (PL).hom ⁻¹ᵁ D0).ι ≫ pullback.fst Y.hom (PL).hom) := by
    infer_instance
  refine Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id
    (slice[Y, scalingActionEndpoint (B := S) (0 : Fin 2)]).left
    (sliceEndpointFstSnd Y (0 : Fin 2)).1
    (pullback.snd Y.hom (PL).hom ⁻¹ᵁ D0) ?_
  rintro _ ⟨y, rfl⟩
  have h2 := (sliceEndpointFstSnd Y (0 : Fin 2)).2
  have happ : (pullback.snd Y.hom (PL).hom)
        ((slice[Y, scalingActionEndpoint (B := S) (0 : Fin 2)]).left y) =
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left (Y.hom y) := by
    have h := congrArg (fun f : Y.left ⟶ (PL).left => f y) h2
    simp only [Scheme.Hom.comp_apply] at h
    exact h
  show (pullback.snd Y.hom (PL).hom)
      ((slice[Y, scalingActionEndpoint (B := S) (0 : Fin 2)]).left y) ∈ D0
  rw [happ]
  have hmem : Y.hom y ∈ ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂) ⁻¹ᵁ
      Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
    rw [scalingActionEndpoint_preimage_basicOpen]
    simp [Scheme.basicOpen_one]
  show π₂ ((scalingActionEndpoint (B := S) (0 : Fin 2)).left (Y.hom y)) ∈
    Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
  exact hmem

end HodgeAtoms
