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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw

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
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Cone facts for the blowup chamber cone `Ct = QW ⊔ closure {q} ⊔ closure {S}`: the
monoid `QW` is contained in `Ct`, its two generators lie in `Ct`, every element of `Ct`
decomposes as an element of `QW` plus multiples of the generators, elements of `QW` have
last coordinate zero, the fibre class `(0,1,0)` lies in `QW`, and the lattice weights of
the generators are `2` and `2(r-1)`. -/
theorem masterFourierBlowupEquiv_coneFacts (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    QW ≤ Ct ∧ ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ Ct ∧
      ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ Ct ∧
      ((0, ![0, 1, 0]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ QW ∧
      ((0, ![0, 0, 1]) + (0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) = (0, ![0, 1, 0]) ∧
      (∀ l ∈ Ct, ∃ d ∈ QW, ∃ i j : ℕ, l = d + (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1]))) ∧
      (∀ d ∈ QW, d.2 2 = 0) ∧ wt (0, ![0, 0, 1]) = 2 ∧ wt (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1) := by
  intro lat QW Ct wt
  have hsub : Ct = QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])} := rfl
  have hS : ((0, ![0, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ Ct := by
    rw [hsub]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure (Set.mem_singleton _))
  have hq : ((0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) ∈ Ct := by
    rw [hsub]
    exact AddSubmonoid.mem_sup_left
      (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure (Set.mem_singleton _)))
  have hQle : QW ≤ Ct := by
    rw [hsub]
    exact le_sup_left.trans le_sup_left
  have hdecomp : ∀ l ∈ Ct, ∃ d ∈ QW, ∃ i j : ℕ,
      l = d + (i • (0, ![0, 0, 1]) + j • (0, ![0, 1, -1])) := by
    intro l hl
    rw [hsub] at hl
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubmonoid.mem_sup.mp hl
    obtain ⟨a, ha, w₁, hw₁, rfl⟩ := AddSubmonoid.mem_sup.mp hu
    obtain ⟨m, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw₁
    obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hv
    refine ⟨a, ha, n, m, ?_⟩
    abel
  have hz2 : ∀ d ∈ QW, d.2 2 = 0 := by
    rintro l ⟨δ, -, hδ⟩
    change l.2 2 = 0
    rw [← hδ]
    rfl
  have hFib := BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  haveI : IsProper (X.over.left ↘ S) := by
    change IsProper X.over.hom
    infer_instance
  have hwtS : wt (0, ![0, 0, 1]) = 2 := by
    change 2 * degreeOnNumericalQuotient (X.over.left ↘ S) _ 0 + 4 * 0 + 2 * (r : ℤ) * 0 +
      2 * 1 = 2
    simp
  have hwtq : wt (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1) := by
    change 2 * degreeOnNumericalQuotient (X.over.left ↘ S) _ 0 + 4 * 0 + 2 * (r : ℤ) * 1 +
      2 * (-1) = 2 * ((r : ℤ) - 1)
    simp
    ring
  have hsum : ((0, ![0, 0, 1]) + (0, ![0, 1, -1]) : N₁[X.over] × (Fin 3 → ℤ)) =
      (0, ![0, 1, 0]) := by
    ext
    · rfl
    · rename_i i
      fin_cases i <;> rfl
  exact ⟨hQle, hS, hq, hFib.2, hsum, hdecomp, hz2, hwtS, hwtq⟩

end HodgeAtoms
