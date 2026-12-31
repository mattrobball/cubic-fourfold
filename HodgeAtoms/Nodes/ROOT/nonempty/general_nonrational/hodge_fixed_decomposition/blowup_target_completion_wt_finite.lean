module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] laurentQuantumModules

set_option cleanup.letToHave false in
/-- Only finitely many curve classes of the blowup target completion have weight at most a given
real number. -/
theorem blowupTargetCompletion_wt_finite
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (db : {a : ℕ // 0 < a} → ℕ) (R : ℝ) :
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    {q : tc.1 | tc.2.2.1 q ≤ R}.Finite := by
  classical
  intro tc
  let XP1 : Over Base := X.over ⊗ Pline
  have hpr1 : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) Base))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  have hphiHat : IsProper DeformationCenter[X.over,I].blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := DeformationCenter[X.over,I].blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let MW := effectiveNumericalCurveClasses w
  let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  have hcoord_inj : Function.Injective lat.1.2.1 :=
    blowupCurveCoordinate_injective (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
  let coordinateEquiv : MW ≃+ lat.2.1.1 :=
    AddSubmonoid.equivMapOfInjective MW lat.1.2.1 hcoord_inj
  have hMW := ampleCurveEnergy_pos_and_finite w ω
  have hsub : {m : MW | ampleCurveEnergy w ω m.1 ≤ R}.Finite :=
    (hMW.2 (R + 1)).subset fun m hm => lt_of_le_of_lt hm (lt_add_one R)
  have hlat : {q : lat.2.1.1 | ampleCurveEnergy w ω (coordinateEquiv.symm q).1 ≤ R}.Finite := by
    refine Set.Finite.subset (hsub.image coordinateEquiv) (fun q hq => ?_)
    exact ⟨coordinateEquiv.symm q, hq, coordinateEquiv.apply_symm_apply q⟩
  exact hlat

end

end HodgeAtoms
