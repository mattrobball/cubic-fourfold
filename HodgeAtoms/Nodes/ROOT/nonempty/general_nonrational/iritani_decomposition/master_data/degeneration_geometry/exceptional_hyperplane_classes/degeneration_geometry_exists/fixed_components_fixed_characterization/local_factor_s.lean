module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.AffineBlowUpAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- In the `s`-chart (`gam = s`), a ring map out of the chart ring invariant under the
`t = -1` twist kills the chart coordinate `s` and every fraction `a / s` with `a` in the
centre ideal on `A`. -/
theorem chartPsiKillsOfSU (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    {B : Type*} [CommRing B] (h2 : IsUnit (2 : B))
    (psi : affineBlowUpAlgebra (chartJ X Z A) (chartSU X A) →+* B)
    (hpsi : psi.comp (chartNuLift X Z A (chartSU X A)
      (chartSU_mem_J X Z A) (Or.inr (chartNuU_sU X A))) = psi) :
    psi (algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
      (affineBlowUpAlgebra (chartJ X Z A) (chartSU X A)) (chartSU X A)) = 0 ∧
      ∀ (a : Γ(X.left, A.1)) (ha : a ∈ chartZA X Z A),
        psi (affineBlowUpAlgebra.frac (I := chartJ X Z A)
          (a := chartSU X A) (chartTmulOne_mem_J X Z A ha)) = 0 := by
  constructor
  · have hnu : chartNuLift X Z A (chartSU X A) (chartSU_mem_J X Z A)
        (Or.inr (chartNuU_sU X A))
        (algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
          (affineBlowUpAlgebra (chartJ X Z A) (chartSU X A)) (chartSU X A)) =
        -algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
          (affineBlowUpAlgebra (chartJ X Z A) (chartSU X A)) (chartSU X A) := by
      rw [chartNuLift_algebraMap, chartNuU_sU X A, map_neg]
    have hval := RingHom.congr_fun hpsi
      (algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) (chartSU X A)) (chartSU X A))
    rw [RingHom.comp_apply, hnu, map_neg] at hval
    exact eqZeroOfNegEqSelfOfIsUnitTwo h2 hval
  · intro a ha
    exact chartFactorS X Z A h2 psi hpsi ha

end HodgeAtoms
