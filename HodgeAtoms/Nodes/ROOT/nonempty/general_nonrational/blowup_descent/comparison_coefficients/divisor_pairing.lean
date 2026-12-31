module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.blowup_source_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map
import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import Hironaka.Scheme.FiniteType
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationInjective.GaloisGenericFibreDescent

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
  MvPowerSeries.WithPiTopology
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

/-- PIECE 3 -/
theorem exists_divisorPairing (X : SmoothProjectiveComplexVariety) {m : ℕ}
    (ξ : Fin m → (TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    letI : LocallyOfFiniteType (X.over.left ↘ Base) :=
      show LocallyOfFiniteType X.structureMap from inferInstance
    letI : IsLocallyNoetherian X.over.left := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    let chow := (cycleClass (X := X.scheme) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.scheme ≤ cyclesOfDimension X.scheme 1
        from fun _ h => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, h x hx, rfl⟩)))
    let cycle : oneCycleGroup X.scheme →+
        Singular.Homology ℚ (TopCat.of (ComplexPoint X.over)) 2 :=
      (projectiveCycleClass X.over 1).toAddMonoidHom.comp
        ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom.comp chow)
    ∃ pairing : Fin m → Effective[X] →+ ℂ,
      ∀ i (β : Effective[X]) (u : oneCycleGroup X.scheme),
        QuotientAddGroup.mk u = β.1 →
          pairing i β = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 (ξ i)
            (cycle u) := by
  letI : LocallyOfFiniteType (X.over.left ↘ Base) :=
    show LocallyOfFiniteType X.structureMap from inferInstance
  letI : IsLocallyNoetherian X.over.left := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
  intro chow cycle
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    show SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.structureMap from inferInstance
  letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  let K := ⨅ L, (oneCyclePairing X.over.hom L).ker
  let ev (i : Fin m) : oneCycleGroup X.scheme →+ ℂ :=
    (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 (ξ i)).toAddMonoidHom.comp cycle
  have hK (i : Fin m) : K ≤ (ev i).ker := fun z hz => AddMonoidHom.mem_ker.mpr
    ((numericalPairing X.over (TopologicalSpace.dim X.over.left)).1 z
      (fun L => AddMonoidHom.mem_ker.mp (AddSubgroup.mem_iInf.mp hz L)) (ξ i))
  refine ⟨fun i => (QuotientAddGroup.lift K (ev i) (hK i)).comp
    (effectiveNumericalCurveClasses X.structureMap).subtype, ?_⟩
  intro i β u hu
  change QuotientAddGroup.lift K (ev i) (hK i) β.1 = _
  rw [← hu]
  rfl

end

end HodgeAtoms
