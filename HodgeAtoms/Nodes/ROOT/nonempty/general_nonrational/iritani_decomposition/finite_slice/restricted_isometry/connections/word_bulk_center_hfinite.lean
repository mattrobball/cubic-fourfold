module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.projected_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.bulk_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.divisor_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.identity
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_add_unit
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_divisor_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.quantum_poincare_basis_homogeneous
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Ord[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (Y).over) ℂ
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (Y).structureMap

attribute [local irreducible] Scheme.IdealSheafData.blowUp quantumPoincareBasis degreewiseBulkCoordinateCompletion
/-- Finite center curve exponents below a weight bound, from finite pushforward fibers. -/
theorem finiteSlice_word_bulk_center_hfinite_aux
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (wtD : ↥(equivariantCurveLattice ℂ X.over I r hr codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1 →+ ℝ)
    (hwt_fin : ∀ Bnd : ℝ, {m : ↥(equivariantCurveLattice ℂ X.over I r hr codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1 | wtD m < Bnd}.Finite) :
    ∀ b : ↥(equivariantCurveLattice ℂ X.over I r hr codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1,
      {dd : effectiveNumericalCurveClasses
          (masterCenterNormalData X I r hr codimension).1.structureMap |
        ∃ a : ↥(equivariantCurveLattice ℂ X.over I r hr codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1,
          (a : (oneCycleGroup X.over.left ⧸
              (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
            (Fin 3 → ℤ)) =
            ((masterFourierNovikovExponents X I r hr codimension g).2.2 dd).1 ∧
          wtD a ≤ wtD b}.Finite := by
  intro b
  let cn := masterCenterNormalData X I r hr codimension
  let inclZ : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
  haveI : IsClosedImmersion inclZ := by
    dsimp only [inclZ]
    infer_instance
  have hcomm : inclZ ≫ X.structureMap = cn.1.structureMap := by
    dsimp only [inclZ]
    rw [Category.assoc]
    exact Over.w cn.2.1.hom
  have hexp_eq : ∀ dd : effectiveNumericalCurveClasses cn.1.structureMap,
      ((masterFourierNovikovExponents X I r hr codimension g).2.2 dd).1 = ((numericalInclusionPushforward inclZ hcomm dd).val, (0 : Fin 3 → ℤ)) := by
    intro dd
    exact masterFourierNovikovExponents_center_fst_apply X I r hr codimension g dd
  have hSM_fin : {βd : ↥(equivariantCurveLattice ℂ X.over I r hr codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1 | wtD βd ≤ wtD b}.Finite :=
    (hwt_fin (wtD b + 1)).subset fun βd (h : wtD βd ≤ wtD b) =>
      lt_of_le_of_lt h (lt_add_one _)
  have hfib_fin : ∀ βd : ↥(equivariantCurveLattice ℂ X.over I r hr codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1,
      {dd : effectiveNumericalCurveClasses cn.1.structureMap |
        ((masterFourierNovikovExponents X I r hr codimension g).2.2 dd).1 = βd.val}.Finite := by
    intro βd
    by_cases hex : ∃ βX : effectiveNumericalCurveClasses X.structureMap, βX.1 = βd.1.1
    · obtain ⟨βX, hβX⟩ := hex
      refine (finitePushforwardFibers inclZ hcomm βX).subset fun dd hd => ?_
      have hd' : ((masterFourierNovikovExponents X I r hr codimension g).2.2 dd).1 = βd.val := hd
      rw [hexp_eq dd] at hd'
      exact Subtype.ext ((congrArg Prod.fst hd').trans hβX.symm)
    · refine Set.finite_empty.subset fun dd hd => ?_
      have hd' : ((masterFourierNovikovExponents X I r hr codimension g).2.2 dd).1 = βd.val := hd
      rw [hexp_eq dd] at hd'
      exact hex ⟨numericalInclusionPushforward inclZ hcomm dd, congrArg Prod.fst hd'⟩
  refine (hSM_fin.biUnion fun βd _ => hfib_fin βd).subset ?_
  rintro dd ⟨a, ha, hwt⟩
  exact Set.mem_biUnion hwt ha.symm

end HodgeAtoms
