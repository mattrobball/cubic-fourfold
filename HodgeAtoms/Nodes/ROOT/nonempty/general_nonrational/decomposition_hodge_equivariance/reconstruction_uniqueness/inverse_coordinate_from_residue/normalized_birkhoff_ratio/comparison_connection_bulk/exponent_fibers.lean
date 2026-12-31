module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_stretch
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.blowup_pair_injective
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.ramified_inverse_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.loop_left_deriv_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_center_star
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.HahnSeries.Map

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The blowup, base and center master Fourier Novikov exponent maps take effective
curve classes to the master lattice, land in the effective monoid on their first
component, and have finite fibers. -/
theorem slice_bulk_exponent_fibers
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    (∀ dd, (exX dd).1 ∈ Wdeg) ∧
    (∀ dd, (exZ dd).1 ∈ Wdeg) ∧
    (∀ dd, (exY dd).1 ∈ Wdeg) ∧
    (∀ x : L, {dd : effectiveNumericalCurveClasses X.structureMap | exX dd = x}.Finite) ∧
    (∀ x : L, {dd : effectiveNumericalCurveClasses cn.1.structureMap | exZ dd = x}.Finite) ∧
    (∀ x : L, {dd : effectiveNumericalCurveClasses Xt.structureMap | exY dd = x}.Finite) := by
  intro Xt cn Wdeg stride L ex exY exX exZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dd
    exact fourierInputMemQW_of_effective X I r hr codimension g dd
  · intro dd
    have hexZ_fst : (exZ dd).1 = (ex.2.2 dd).1 :=
      Prod.ext rfl (by
        have h := congrArg Prod.snd
          (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g dd)
        simpa using h.symm)
    rw [hexZ_fst]
    exact fourierInputExponentZ_fst_mem X I r hr codimension g dd
  · intro dd
    exact fourierInputMemQW_of_effective X I r hr codimension g
      ⟨(ex.2.1 dd).1,
        masterFourierNovikovExponents_blowup_fst_mem_effective X I r hr codimension g dd⟩
  · intro x
    refine Set.Subsingleton.finite fun d hd d' hd' => Subtype.ext ?_
    simpa [exX] using congrArg (fun z : L => z.1.1) (hd.trans hd'.symm)
  · intro x
    have hZfin : ∀ y : N₁[X.over],
        {d : effectiveNumericalCurveClasses cn.1.structureMap |
          (ex.2.2 d).1.1 = y}.Finite := by
      intro y
      exact (slice_center_exponent_facts X I r hr codimension g).2.1
        ⟨0, by omega⟩ y
    refine (hZfin x.1.1).subset ?_
    intro d hd
    simpa [exZ] using congrArg (fun z : L => z.1.1) hd
  · intro x
    have hstride_pos : (0 : ℤ) < (stride : ℤ) := by
      dsimp only [stride]
      split_ifs <;> norm_num
    have hr1_pos : (0 : ℤ) < (r : ℤ) - 1 := by omega
    refine Set.Subsingleton.finite fun d hd d' hd' => ?_
    have hY := hd.trans hd'.symm
    have hpush_eq : (ex.2.1 d).1 = (ex.2.1 d').1 := by
      simpa [exY] using congrArg (fun z : L => z.1.1) hY
    have hq_eq : (ex.2.1 d).2 2 = (ex.2.1 d').2 2 := by
      have h := congrArg (fun z : L => z.2) hY
      dsimp only [exY] at h
      exact mul_left_cancel₀ (mul_ne_zero (ne_of_gt hstride_pos) (ne_of_gt hr1_pos)) h
    haveI : IsProper I.blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    haveI : IsProper (Bl[X.over,I]).hom :=
      inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
    have hbd1 := masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
    have hbd2 := masterFourierNovikovExponents_blowup_apply X I r hr codimension g d'
    have hp1 : ((masterFourierNovikovExponents X I r hr codimension g).2.1 d).1 =
        ((masterFourierNovikovExponents X I r hr codimension g).2.1 d').1 := by
      simpa only [ex] using hpush_eq
    have hq1 : ((masterFourierNovikovExponents X I r hr codimension g).2.1 d).2 2 =
        ((masterFourierNovikovExponents X I r hr codimension g).2.1 d').2 2 := by
      simpa only [ex] using hq_eq
    rw [hbd1, hbd2] at hp1 hq1
    exact Subtype.ext (blowupPushforwardExceptionalDegree_injective X I r hr codimension g
      (Prod.ext (by simpa using hp1) (by simpa using hq1)))
