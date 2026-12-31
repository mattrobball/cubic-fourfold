module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action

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

/-- In a ring where `2` is a unit, `x = -x` implies `x = 0` (ring homs only,
no algebra structure mentioned). -/
theorem eqZeroOfNegEqSelfOfIsUnitTwo {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {x : R} (h : -x = x) : x = 0 := by
  obtain ⟨u, hu⟩ := h2
  have h2x : (2 : R) * x = 0 := by
    rw [two_mul]
    calc x + x = x + (-x) := by rw [h]
      _ = 0 := add_neg_cancel x
  rw [← hu] at h2x
  have e : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
    simp [← Units.val_mul]
  calc x = ((u⁻¹ : Rˣ) : R) * ((u : R) * x) := by
        rw [← mul_assoc, e, one_mul]
    _ = 0 := by rw [h2x, mul_zero]

/-- Chart case `gam = a ⊗ 1` (invariant generator): a ring map out of the
chart ring invariant under `chartNuLift` kills the fraction of `s`. -/
theorem chartFactorInvariant (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) {a : Γ(X.left, A.1)} (ha : a ∈ chartZA X Z A)
    {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (psi : affineBlowUpAlgebra (chartJ X Z A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) →+* R)
    (hpsi : psi.comp (chartNuLift X Z A (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
      (chartTmulOne_mem_J X Z A ha) (Or.inl (chartNuU_tmul_one X A a))) = psi) :
    psi (affineBlowUpAlgebra.frac (I := chartJ X Z A)
      (a := a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) (chartSU_mem_J X Z A)) = 0 := by
  apply eqZeroOfNegEqSelfOfIsUnitTwo h2
  have h := RingHom.congr_fun hpsi (affineBlowUpAlgebra.frac (I := chartJ X Z A)
    (a := a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) (chartSU_mem_J X Z A))
  rw [RingHom.comp_apply,
    chartNuLift_frac_sU X Z A (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
      (chartTmulOne_mem_J X Z A ha) (chartNuU_tmul_one X A a), map_neg] at h
  exact h

/-- Chart case `gam = s` (anti-invariant generator): a ring map out of the
chart ring invariant under `chartNuLift` kills the fractions of `a ⊗ 1`. -/
theorem chartFactorS (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens)
    {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (psi : affineBlowUpAlgebra (chartJ X Z A) (chartSU X A) →+* R)
    (hpsi : psi.comp (chartNuLift X Z A (chartSU X A) (chartSU_mem_J X Z A)
      (Or.inr (chartNuU_sU X A))) = psi)
    {a : Γ(X.left, A.1)} (ha : a ∈ chartZA X Z A) :
    psi (affineBlowUpAlgebra.frac (I := chartJ X Z A) (a := chartSU X A)
      (chartTmulOne_mem_J X Z A ha)) = 0 := by
  apply eqZeroOfNegEqSelfOfIsUnitTwo h2
  have h := RingHom.congr_fun hpsi (affineBlowUpAlgebra.frac (I := chartJ X Z A)
    (a := chartSU X A) (chartTmulOne_mem_J X Z A ha))
  rw [RingHom.comp_apply, chartNuLiftS_frac_tmul X Z A ha, map_neg] at h
  exact h

end HodgeAtoms
