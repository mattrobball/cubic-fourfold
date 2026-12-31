module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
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
/-- Over the zero class of the base and at the trivial bulk monomial the Fourier parameter of the blowup
has only a component of degree zero. The exponents over the zero class of the base are multiples of the
class of an exceptional line; its first Chern number is positive, and the parameter is homogeneous. -/
theorem masterFourierBlowupPrimary_over_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∀ l : Λ, (blowupSubstitutionCoordinates N₁[X.over]
          (ramificationIndex (r : ℤ) (by exact_mod_cast hr))).1 l = 0 →
        ∀ k : ℕ, k ≠ 0 → (P.blowup.primary l 0) k = 0 : Prop) := by
  intro F A H Lam lat QW CX Ct b one degree hdeg P hP l hl k hk
  let s : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  have hl' : (blowupSubstitutionCoordinates N₁[X.over] s).1 l = 0 := hl
  by_contra hne
  have hlCt : l ∈ Ct := by
    by_contra hnot
    exact hne (by
      have hz := (P.blowup.support l 0 (Or.inl hnot)).1
      rw [hz]
      exact DFinsupp.zero_apply k)
  have hconesCt : Ct = QW ⊔ AddSubmonoid.closure {((0, ![0, 1, -1]) : Lam)} ⊔
      AddSubmonoid.closure {((0, ![0, 0, 1]) : Lam)} :=
    (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).2
  rw [hconesCt] at hlCt
  obtain ⟨q, hqQW, a, c, hdecomp⟩ :=
    mem_sup_two_closures (Q := QW)
      (g := ((0, ![0, 1, -1]) : Lam)) (h := ((0, ![0, 0, 1]) : Lam)) hlCt
  have hq2 : q.2 2 = 0 :=
    masterQW_snd_two_eq_zero X I r hr codimension g ω N q hqQW
  have hsubQ : (blowupSubstitutionCoordinates N₁[X.over] s).1 q = q := by
    rw [blowupSubstitution_fst_apply]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i
    · rfl
    · simp [hq2]
    · simp [hq2]
  have hsubG : (blowupSubstitutionCoordinates N₁[X.over] s).1
      ((0, ![0, 1, -1]) : Lam) = 0 := by
    rw [blowupSubstitution_fst_apply]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have hsubS : (blowupSubstitutionCoordinates N₁[X.over] s).1
      ((0, ![0, 0, 1]) : Lam) = ((0, ![0, 1, 0]) : Lam) := by
    rw [blowupSubstitution_fst_apply]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have hqby : q + c • ((0, ![0, 1, 0]) : Lam) = 0 := by
    have h := congrArg (fun v : Lam =>
      (blowupSubstitutionCoordinates N₁[X.over] s).1 v) hdecomp
    simp only [map_add, map_nsmul, hsubQ, hsubG, hsubS, smul_zero, add_zero, hl'] at h
    exact h
  obtain ⟨E, hEQW, hEqgen, hESgen, hEypos⟩ :=
    masterEnergyExtension_exists X I r hr codimension g ω N
  have hEq_nn : 0 ≤ E q := by
    rw [hEQW ⟨q, hqQW⟩]
    by_cases hq0 : (⟨q, hqQW⟩ : QW) = 0
    · rw [hq0, map_zero]
    · exact le_of_lt ((masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1
        ⟨q, hqQW⟩ hq0)
  have hEy_nn : 0 ≤ E ((0, ![0, 1, 0]) : Lam) := hEypos.le
  have hEqb : E q + c • E ((0, ![0, 1, 0]) : Lam) = 0 := by
    have h := congrArg E hqby
    rw [map_add, map_nsmul, map_zero] at h
    exact h
  have hE_q_zero : E q = 0 := by
    have hc_nn : 0 ≤ c • E ((0, ![0, 1, 0]) : Lam) := nsmul_nonneg hEy_nn c
    linarith
  have hc_zero : c = 0 := by
    have hcEy_zero : c • E ((0, ![0, 1, 0]) : Lam) = 0 := by linarith
    by_contra hc
    have hpos : 0 < c • E ((0, ![0, 1, 0]) : Lam) := nsmul_pos hEypos (k := c) hc
    linarith
  have hq_zero : q = 0 := by
    by_contra hqne
    have hqsub : (⟨q, hqQW⟩ : QW) ≠ 0 := fun h => hqne (congrArg Subtype.val h)
    have hpos := (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1
      ⟨q, hqQW⟩ hqsub
    have hE0' := hEQW ⟨q, hqQW⟩
    rw [hE_q_zero] at hE0'
    linarith
  have hl_eq : l = a • ((0, ![0, 1, -1]) : Lam) := by
    rw [← hdecomp, hq_zero, hc_zero]
    simp
  have hwg : lat.1.2.2.2 ((0, ![0, 1, -1]) : Lam) = 2 * ((r : ℤ) - 1) :=
    (equivariantCurveLattice_chamber_generators ℂ X.over I r hr codimension _ g).2.1
  have hwl : lat.1.2.2.2 l = (a : ℤ) * (2 * ((r : ℤ) - 1)) := by
    rw [hl_eq, map_nsmul, hwg]
    exact nsmul_eq_mul a (2 * ((r : ℤ) - 1))
  by_cases ha : a = 0
  · have hlzero : l = 0 := by rw [hl_eq, ha]; simp
    have hPzero : P.blowup.primary 0 0 = 0 :=
      (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N
        b one degree hdeg P hP).2.1
    have hlk : P.blowup.primary l 0 = 0 := by
      rw [hlzero]
      exact hPzero
    rw [hlk] at hne
    exact hne (DFinsupp.zero_apply k)
  · have hdeg := P.blowup.primary_degree l 0 k hne
    simp only [Finsupp.sum_zero_index] at hdeg
    rw [hwl] at hdeg
    have hapos : (1 : ℤ) ≤ (a : ℤ) := by
      have : 0 < a := Nat.pos_of_ne_zero ha
      exact_mod_cast this
    have hkpos : (1 : ℤ) ≤ (k : ℤ) := by
      have : 0 < k := Nat.pos_of_ne_zero hk
      exact_mod_cast this
    have hr' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have h2 : (1 : ℤ) ≤ 2 * ((r : ℤ) - 1) := by linarith
    have hprod : (2 : ℤ) ≤ (a : ℤ) * (2 * ((r : ℤ) - 1)) := by nlinarith
    linarith

end HodgeAtoms
