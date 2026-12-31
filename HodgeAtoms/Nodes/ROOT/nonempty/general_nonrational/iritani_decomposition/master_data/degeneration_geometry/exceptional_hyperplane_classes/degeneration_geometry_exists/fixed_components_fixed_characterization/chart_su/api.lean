module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.FormalScheme.FormalSpectrumFpqcSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineBaseChange
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Smooth.CotangentRestrictNatural
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization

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

/-- The chart coordinate `s` of the tensor chart ring is `1 ⊗ plChartS0`. -/
theorem chartSU_def (X : Over S) (A : X.left.affineOpens) :
    chartSU X A = (1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0 := by
  unfold chartSU
  rfl

/-- The chart ideal of `Z` on an affine open `A` is `Z.ideal A`. -/
theorem chartZA_def (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens) :
    chartZA X Z A = Z.ideal A := by
  unfold chartZA
  rfl

/-- The twist lift `chartNuLift` extends the twist `chartNuU` on the base ring. -/
theorem chartNuLift_algebraMap (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) (hgamJ : gam ∈ chartJ X Z A)
    (hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam)
    (x : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) :
    chartNuLift X Z A gam hgamJ hgam
        (algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
          (affineBlowUpAlgebra (chartJ X Z A) gam) x) =
      algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gam) (chartNuU X A x) := by
  unfold chartNuLift
  exact RingHom.congr_fun
    (affineBlowUpAlgebra.lift_comp_algebraMap
      ((algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gam)).comp (chartNuU X A).toRingHom)
      hgamJ (chartNuLiftCond_g X Z A gam hgamJ hgam)
      (chartNuLiftCond_J X Z A gam hgamJ hgam)) x

end HodgeAtoms
