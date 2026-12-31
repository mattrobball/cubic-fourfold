module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- Restrict the dual-basis output for a Laurent-valued table of marked
correlators. The order and signs are those of the equivariant big J-function. -/
def bigJFixed_stageOutput {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [AddCommGroup H] [Module ℂ H]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M)
    (n : ℕ) (t : EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (corr : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ) (k₀ : ℕ) :
    EulerStage ω degx pos n ⊗[ℂ] H :=
  ∑ i, restrict (stageBasisCoordinates ω degx pos b n
    (eulerStageTwist ω degx pos degΓ (deg i) n
        (∑ᶠ a ∈ {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
            ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)},
          (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
            Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
            eulerStageCorrelator ω degx pos degΓ (fun m d (a : Fin m → ν →₀ ℂ) k =>
              ∑ i : Fin m → ν, (∏ j, a j (i j)) • corr m d i k)
              Finsupp.basisSingleOne deg n a.2.1
              (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
                (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) t)
                (1 ⊗ₜ[ℂ] Finsupp.single i 1))
              (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀))) (bd i))

end HodgeAtoms
