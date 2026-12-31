module
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.infinity_degree_nonneg
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.zero_survives

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.cutoff
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.lim_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_transform_fiber_mem_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_exceptional_fiber_line_mem_qw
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
/-- The primary parameters of a geometric Fourier unit factorization have no constant term:
in the source and blowup chambers because zero does not survive to the lead exponent, and
at the center by the pole bound at nonpositive powers. -/
@[blueprint "geometric_fourier_unit_factorization_primary_zero"]
theorem geometricFourierUnitFactorization_primary_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    (by
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let Ct := lat.2.1.2.2
    exact ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g
        (fun (a : Fin N ×ₗ ℕ) => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      P.source.primary 0 0 = 0 ∧ P.blowup.primary 0 0 = 0 ∧
        ∀ j, (P.center j).primary 0 0 = 0 : Prop) := by
  intro F A H Lam lat QW CX Ct b one degree hdeg P hP
  let frame : MasterEquivariantFrame X I g N := ⟨b, degree, hdeg⟩
  have hframe : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P := hP
  have hconesCX : CX = QW ⊔ AddSubmonoid.closure {((0, ![1, 0, -1]) : Lam)} ⊔
      AddSubmonoid.closure {((0, ![0, -1, 1]) : Lam)} :=
    (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1
  have hconesCt : Ct = QW ⊔ AddSubmonoid.closure {((0, ![0, 1, -1]) : Lam)} ⊔
      AddSubmonoid.closure {((0, ![0, 0, 1]) : Lam)} :=
    (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).2
  obtain ⟨hpos, -⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
  have hnnE : ∀ β : QW, 0 ≤ masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω β := by
    intro β
    by_cases h0 : β = 0
    · rw [h0, map_zero]
    · exact le_of_lt (hpos β h0)
  obtain ⟨Eext, hEextQW, hEg3, hEg4, hEy⟩ :=
    masterEnergyExtension_exists X I r hr codimension g ω N
  have hQ : ∀ q ∈ QW, ∀ d ∈ QW, q + d = 0 → d = 0 := by
    intro q hq d hd hsum
    have hsum' : (⟨q, hq⟩ : QW) + ⟨d, hd⟩ = 0 := Subtype.ext hsum
    have hE := congrArg (masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω) hsum'
    rw [map_add, map_zero] at hE
    by_contra hd0
    have hne : (⟨d, hd⟩ : QW) ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
    have h1 := hnnE ⟨q, hq⟩
    have h2 := hpos ⟨d, hd⟩ hne
    linarith
  have hEpos : ∀ q ∈ QW, q ≠ 0 → 0 < Eext q := by
    intro q hq hq0
    rw [hEextQW ⟨q, hq⟩]
    refine hpos _ ?_
    intro h
    exact hq0 (congrArg Subtype.val h)
  have hqexp : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent
      (N₁[X.over]) = ((0, ![0, 1, -1]) : Lam) := by
    ext
    · rfl
    · rename_i i
      fin_cases i <;> rfl
  have hsurvCX : ((0 : Lam) ∈ CX ∧ (0 : Lam) - (0, ![0, -1, 1]) ∉ CX ∧
      ∀ d ∈ QW, d ≠ 0 → (0 : Lam) - d ∉ CX) :=
    ⟨zero_mem _, by
      rw [hconesCX]
      exact (source_chamber_zero_survives QW
        (fun q hq => masterQW_snd_two_eq_zero X I r hr codimension g ω N q hq)
        (fun q hq => masterQW_infinityDegree_nonneg X I r hr codimension g ω N q hq) hQ).1,
     by
      rw [hconesCX]
      exact (source_chamber_zero_survives QW
        (fun q hq => masterQW_snd_two_eq_zero X I r hr codimension g ω N q hq)
        (fun q hq => masterQW_infinityDegree_nonneg X I r hr codimension g ω N q hq) hQ).2⟩
  have hsurvCt : ((0 : Lam) ∈ Ct ∧ (0 : Lam) -
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent
        (N₁[X.over]) ∉ Ct ∧ ∀ d ∈ QW, d ≠ 0 → (0 : Lam) - d ∉ Ct) :=
    ⟨zero_mem _, by
      rw [hqexp, hconesCt]
      exact (blowup_chamber_zero_survives QW Eext hEpos (by rw [hEg3]; exact hEy) hEg4.ge).1,
     by
      rw [hconesCt]
      exact (blowup_chamber_zero_survives QW Eext hEpos (by rw [hEg3]; exact hEy) hEg4.ge).2⟩
  refine ⟨?_, ?_, fun j => ?_⟩
  · have h := (geometricFourierUnitFactorization_source_norm X I r hr codimension g frame one P
      hframe 0 hsurvCX).1
    rw [if_neg] at h
    · exact h
    · intro hcon
      have h1 := congrFun (congrArg Prod.snd hcon) 0
      simp at h1
  · have h := (geometricFourierUnitFactorization_blowup_norm X I r hr codimension g frame one P
      hframe 0 hsurvCt).1
    rw [if_neg] at h
    · exact h
    · intro hcon
      have h1 := congrFun (congrArg Prod.snd hcon) 2
      simp at h1
  · exact GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos X I r hr codimension
      g frame one P hframe j 0 le_rfl

end HodgeAtoms
