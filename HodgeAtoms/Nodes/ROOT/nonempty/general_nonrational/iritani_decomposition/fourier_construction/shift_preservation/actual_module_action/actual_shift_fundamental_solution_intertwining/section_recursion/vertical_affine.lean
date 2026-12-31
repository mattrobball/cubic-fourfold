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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.chamber_energy_product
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

theorem masterVerticalZero_affine (X : SmoothProjectiveComplexVariety)
    {C : Scheme} (u : C ⟶ (X.over ⊗ Pline).left) (x : X.scheme)
    (hx : ∀ c : C, (fst X.over Pline).left (u c) = x)
    (hz : ∀ c : C, (snd X.over Pline).left (u c) ∈
      (scalingActionEndpoint (B := S) 0).left.ker.support) :
    ∃ U : (X.over ⊗ Pline).left.Opens, IsAffineOpen U ∧ ∀ c : C, u c ∈ U := by
  let e := (scalingActionEndpoint (B := S) 0).left
  have he : e ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := Over.w _
  have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  letI : IsClosedImmersion e := Scheme.Hom.isClosedImmersion_of_comp_eq_id _ he
  have hSpecPt : ∀ a b : Spec (CommRingCat.of ℂ), a = b := by
    intro a b
    apply PrimeSpectrum.ext
    have key : ∀ p : Spec (CommRingCat.of ℂ), p.asIdeal = ⊥ := by
      intro p
      rw [eq_bot_iff]
      intro c hc
      rw [Ideal.mem_bot]
      by_contra hc0
      have h1 : (1 : ℂ) ∈ p.asIdeal := by
        have hmul := Ideal.mul_mem_left p.asIdeal c⁻¹ hc
        rwa [inv_mul_cancel₀ hc0] at hmul
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 isUnit_one)
    rw [key a, key b]
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.scheme.Opens) from trivial)
  obtain ⟨V, hV, heV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show e (genericPoint S) ∈ (⊤ : (P1).Opens) from trivial)
  refine ⟨_, isAffineOpen_pullback_preimage_inf X.over.hom (ProjectiveSpace.toBase (Fin 2) S) hU hV, ?_⟩
  intro c
  change (fst X.over Pline).left (u c) ∈ U ∧ (snd X.over Pline).left (u c) ∈ V
  refine ⟨(hx c).symm ▸ hxU, ?_⟩
  have h : (snd X.over Pline).left (u c) ∈ (e.ker.support : Set (Pline).left) := hz c
  rw [Scheme.Hom.support_ker, e.isClosedMap.isClosed_range.closure_eq] at h
  obtain ⟨t, ht⟩ := h
  rw [← ht, hSpecPt t (genericPoint S)]
  exact heV

end HodgeAtoms
