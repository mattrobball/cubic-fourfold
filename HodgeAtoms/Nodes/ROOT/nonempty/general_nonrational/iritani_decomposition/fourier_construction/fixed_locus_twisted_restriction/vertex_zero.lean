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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_laurent
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public section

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

open Finset
open scoped Classical
/-- Insertion of the Euler twisted dual basis class detects its scalar at every finite stage. -/
theorem bigJFixed_vertex_zero :
    ∀ (F : SmoothProjectiveComplexVariety) {Wt : Finset ℤ} (hw : 0 ∉ Wt)
      (V : Wt → FiniteLocallyFreeSheaf F.scheme) {ν : Type} [Fintype ν] [DecidableEq ν]
      (φ : Module.Basis ν ℂ (CohomologyRing F)) (r : ν)
      {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
      (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n j : ℕ) (s : EulerStage ω degx pos n),
    insertLaurentClass ω degx pos n j s
      (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ r)) = 0 → s = 0 := by
  intro F Wt hw V ν _ _ φ r Γ J _ _ ω degx pos n j s h
  have hcoeff : ∀ X : LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F,
      eulerLoopCoeff ω degx pos (CohomologyRing F) n (-(j : ℤ) - 1)
        (insertLaurentClass ω degx pos n j s X) =
      TensorProduct.map ((LinearMap.mulRight ℂ s).comp
        (laurentToEulerStage ω degx pos n).toLinearMap) LinearMap.id X := by
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul u hh =>
      rw [insertLaurentClass_tmul, eulerLoopCoeff_def, LinearMap.rTensor_tmul]
      change (HahnSeries.single (-(j : ℤ) - 1)
        (laurentToEulerStage ω degx pos n u * s)).coeff (-(j : ℤ) - 1) ⊗ₜ[ℂ] hh =
        ((LinearMap.mulRight ℂ s) (laurentToEulerStage ω degx pos n u)) ⊗ₜ[ℂ] hh
      rw [HahnSeries.coeff_single_same]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
  have hZ : TensorProduct.map ((LinearMap.mulRight ℂ s).comp
        (laurentToEulerStage ω degx pos n).toLinearMap) LinearMap.id
      (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ r)) = 0 := by
    have hh := congrArg (eulerLoopCoeff ω degx pos (CohomologyRing F) n (-(j : ℤ) - 1)) h
    rw [hcoeff, map_zero] at hh
    exact hh
  obtain ⟨e, he, -⟩ := bigJFixed_tensor_laurent (CohomologyRing F)
  have hE : e (equivariantEulerClass F hw V) =
      gradedBundleEquivariantEulerClass F Wt V := by
    apply LaurentPolynomial.ext
    intro l
    rw [he, laurentTensorCoeff_equivariantEulerClass]
  obtain ⟨Φ, -, inv, hinv, -⟩ := bigJFixed_euler_inverse F hw V
  have hJ : e.symm inv * equivariantEulerClass F hw V = 1 := by
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, hE, hinv, map_one]
  have key : ∀ Jc Y : LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F,
      TensorProduct.map ((LinearMap.mulRight ℂ s).comp
          (laurentToEulerStage ω degx pos n).toLinearMap) LinearMap.id (Jc * Y) =
        Algebra.TensorProduct.map (laurentToEulerStage ω degx pos n)
            (AlgHom.id ℂ (CohomologyRing F)) Jc *
          TensorProduct.map ((LinearMap.mulRight ℂ s).comp
            (laurentToEulerStage ω degx pos n).toLinearMap) LinearMap.id Y := by
    intro Jc Y
    induction Jc using TensorProduct.inductionOn with
    | tmul u hh =>
      induction Y using TensorProduct.inductionOn with
      | tmul v x =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.tmul_mul_tmul]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
          LinearMap.id_apply, AlgHom.id_apply, map_mul]
        rw [mul_assoc]
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  have hs0 : s ⊗ₜ[ℂ] dualVectors F φ r = 0 := by
    have hstep := key (e.symm inv)
      (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ r))
    rw [← mul_assoc (e.symm inv) (equivariantEulerClass F hw V)
      (1 ⊗ₜ[ℂ] dualVectors F φ r), hJ, one_mul, hZ, mul_zero] at hstep
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_one, LinearMap.mulRight_apply, LinearMap.id_apply, one_mul] at hstep
    exact hstep
  have htest : ((TensorProduct.rid ℂ (EulerStage ω degx pos n)).toLinearMap.comp
      (((cohomologyForm F).comp (LinearMap.mulLeft ℂ (φ r))).lTensor
        (EulerStage ω degx pos n))) (s ⊗ₜ[ℂ] dualVectors F φ r) = s := by
    have hform : cohomologyForm F (φ r * dualVectors F φ r) = 1 := by
      rw [cohomologyForm_dual]
      simp
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      LinearEquiv.coe_toLinearMap, LinearMap.mulLeft_apply, hform, one_smul]
  rw [hs0, map_zero] at htest
  exact htest.symm

end HodgeAtoms
