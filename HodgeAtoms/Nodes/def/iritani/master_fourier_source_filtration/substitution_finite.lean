module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_exceptional_fiber_line_mem_qw
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.finite_substitution_of_energy

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- Only finitely many chamber exponents of bounded degree contribute to a given exponent after
the substitution of the exceptional variable. -/
@[blueprint "master_fourier_chamber_substitution_finite"]
theorem masterFourierChamber_substitution_finite (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sub := blowupSubstitutionCoordinates N₁[X.over] s
    ∀ (l : Λ) (B : ℤ), {d : Λ | d ∈ Ct ∧ wt d ≤ B ∧ l - sub.1 d ∈ QW}.Finite := by
  intro Λ lat QW Ct wt s sub l B
  have hgen := equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g
  have hwS : wt (0, ![0, 0, 1]) = 2 := hgen.1
  have hwQ : wt (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1) := hgen.2.1
  have hφval : ∀ β : QW,
      (masterEffectiveToOrdinary X.over I r hr codimension g β).val = β.val :=
    fun β => masterEffectiveToOrdinary_val_eq X.over I r hr codimension _ g β
  have hQ3 : ∀ q ∈ QW, q.2 2 = 0 := by
    intro q hq
    have h2 := (masterEffectiveToOrdinary X.over I r hr codimension g ⟨q, hq⟩).2
    rw [hφval ⟨q, hq⟩] at h2
    have h3 : q ∈ masterOrdinaryCoordinateSubgroup N₁[X.over] := h2
    exact h3
  have hsubQ : ∀ q ∈ QW, sub.1 q = q := by
    intro q hq
    have hm := hQ3 q hq
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · change q.2 1 + q.2 2 = q.2 1
      rw [hm, add_zero]
    · exact hm.symm
  have hsubS : sub.1 (0, ![0, 0, 1]) = (0, ![0, 1, 0]) := rfl
  have hsubQv : sub.1 (0, ![0, 1, -1]) = 0 :=
    Prod.ext rfl (by funext i; fin_cases i <;> rfl)
  have hdecomp : ∀ d ∈ Ct, ∃ d0 ∈ QW, ∃ i j : ℕ,
      d = d0 + i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1]) := by
    intro d hd
    have hd' : d ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} := hd
    rw [AddSubmonoid.mem_sup] at hd'
    obtain ⟨y1, hy1, z2, hz2, rfl⟩ := hd'
    rw [AddSubmonoid.mem_sup] at hy1
    obtain ⟨d0, hd0, z1, hz1, rfl⟩ := hy1
    rw [AddSubmonoid.mem_closure_singleton] at hz1 hz2
    obtain ⟨j, rfl⟩ := hz1
    obtain ⟨i, rfl⟩ := hz2
    refine ⟨d0, hd0, i, j, ?_⟩
    abel
  have hyQW : (0, ![0, 1, 0]) ∈ QW :=
    blowupExceptionalFiberLine_mem_qW ℂ X.over I r hr codimension _ g
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  have hcoord := masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g
  have hposfin := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
  have hpos : ∀ β : QW, β ≠ 0 →
      0 < masterEffectiveEnergy X.over I r hr codimension g hcoord ω β := hposfin.1
  have hfin : ∀ B : ℝ, {β : QW |
      masterEffectiveEnergy X.over I r hr codimension g hcoord ω β < B}.Finite :=
    hposfin.2
  let pr : Λ →+ Λ :=
    { toFun := fun v => (v.1, ![v.2 0, v.2 1, 0])
      map_zero' := Prod.ext rfl (by funext i; fin_cases i <;> rfl)
      map_add' := fun u v => Prod.ext rfl (by funext i; fin_cases i <;> rfl) }
  have hprQ : ∀ q ∈ QW, pr q = q := by
    intro q hq
    have hm := hQ3 q hq
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hm.symm
  let E : Λ →+ ℝ := (masterOrdinaryEnergy X.over I r hr codimension g hcoord ω).comp
    (pr.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X.over]) (fun v => rfl))
  have hEeq : ∀ q (hq : q ∈ QW), E q =
      masterEffectiveEnergy X.over I r hr codimension g hcoord ω ⟨q, hq⟩ := by
    intro q hq
    have h1 : pr.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X.over])
        (fun v => rfl) q
        = masterEffectiveToOrdinary X.over I r hr codimension g ⟨q, hq⟩ :=
      Subtype.ext ((hprQ q hq).trans (hφval ⟨q, hq⟩).symm)
    show (masterOrdinaryEnergy X.over I r hr codimension g hcoord ω)
        (pr.codRestrict (masterOrdinaryCoordinateSubgroup N₁[X.over]) (fun v => rfl) q)
      = masterEffectiveEnergy X.over I r hr codimension g hcoord ω ⟨q, hq⟩
    rw [h1]
    exact (masterEffectiveEnergy_apply X.over I r hr codimension _ g hcoord ω
      ⟨q, hq⟩).symm
  have hEnonneg : ∀ q ∈ QW, 0 ≤ E q := by
    intro q hq
    rw [hEeq q hq]
    by_cases h0 : (⟨q, hq⟩ : QW) = 0
    · show (0 : ℝ) ≤ masterEffectiveEnergy X.over I r hr codimension g hcoord ω
        (⟨q, hq⟩ : QW)
      simp only [h0, map_zero, le_refl]
    · exact (hpos ⟨q, hq⟩ h0).le
  have hyne : (⟨(0, ![0, 1, 0]), hyQW⟩ : QW) ≠ 0 := by
    intro h
    have h2 := congrArg (fun v : Λ => v.2 1) (congrArg Subtype.val h)
    simp at h2
  have hEyE : 0 < E (0, ![0, 1, 0]) := by
    rw [hEeq _ hyQW]
    exact hpos _ hyne
  have hEfin : ∀ B : ℝ, {q : Λ | q ∈ QW ∧ E q < B}.Finite := by
    intro B
    refine Set.Finite.subset (Set.Finite.image Subtype.val (hfin B)) ?_
    intro q hq
    obtain ⟨hqQ, hqB⟩ := hq
    rw [hEeq q hqQ] at hqB
    exact ⟨⟨q, hqQ⟩, hqB, rfl⟩
  exact finite_substitution_of_energy QW Ct E wt (0, ![0, 1, 0]) (0, ![0, 0, 1])
    (0, ![0, 1, -1]) sub.1 (2 * ((r : ℤ) - 1))
    hdecomp hsubQ hsubS hsubQv hEnonneg hEyE hEfin hwS hwQ (by omega) l B

end HodgeAtoms
