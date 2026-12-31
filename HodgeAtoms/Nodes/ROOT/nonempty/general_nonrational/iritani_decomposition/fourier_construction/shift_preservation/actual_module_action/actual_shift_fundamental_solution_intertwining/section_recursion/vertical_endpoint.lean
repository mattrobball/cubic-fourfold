module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.infinity_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_cartier
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.numerical_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree

import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.coherent_rank_twist.generic_iso
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "P1" => ProjectiveSpace (Fin 2) S

theorem masterVerticalEndpointDegree
    (h₀ : (scalingActionEndpoint (B := S) 0).left.ker.IsEffectiveCartier)
    (h₁ : (scalingActionEndpoint (B := S) 1).left.ker.IsEffectiveCartier)
    (β : oneCycleGroup P1 ⧸
      (⨅ M : InvertibleSheaf P1, (oneCyclePairing (ProjectiveSpace.toBase (Fin 2) S) M).ker)) :
    degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) h₀.toInvertibleSheaf.dual β =
    degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) h₁.toInvertibleSheaf.dual β := by
  letI : (P1).Over S := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  haveI : (P1).IsCurveOver ℂ :=
    BlowupCoefficientRings.blowupStrictFiberProjectiveLineIsCurve (K := ℂ)
  haveI : SmoothOfRelativeDimension 1 (P1 ↘ S) :=
    projective_space_smooth_relative_dimension 1
  have : IsProper (Pline).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  have : IsProper ((Pline).left ↘ S) := inferInstanceAs (IsProper (Pline).hom)
  have : SmoothOfRelativeDimension 1 ((Pline).left ↘ S) := projective_space_smooth_relative_dimension 1
  have : ConnectedSpace (Pline).left := inferInstanceAs (ConnectedSpace P1)
  obtain ⟨m, hm⟩ := masterProjectiveLine_degree_eq_mul_eulerDegree β
  have hdeg_end : ∀ (i : Fin 2) (hi : (scalingActionEndpoint (B := S) i).left.ker.IsEffectiveCartier),
      hi.toInvertibleSheaf.dual.eulerDegree ℂ = 1 := fun i hi => by
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk,
      hi.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth ℂ _ (default : S)]
    have : IsClosedImmersion (scalingActionEndpoint (B := S) i).left :=
      Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (Over.w (scalingActionEndpoint (B := S) i))
    have hsec : (scalingActionEndpoint (B := S) i).left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
      Over.w (scalingActionEndpoint (B := S) i)
    exact_mod_cast congrFun (Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id _ hsec) (default : S)
  rw [hm, hm, hdeg_end 0 h₀, hdeg_end 1 h₁]

end HodgeAtoms
