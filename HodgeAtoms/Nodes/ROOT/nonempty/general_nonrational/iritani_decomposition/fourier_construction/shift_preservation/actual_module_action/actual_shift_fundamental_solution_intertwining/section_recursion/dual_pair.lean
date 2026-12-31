module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_equivariance

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.Algebra.DualNumber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.exceptional_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_ends_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_inclusion_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.orbit_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion_dual_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.«def».iritani.master_borel_mixed_blowup.line_points
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
public import StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Immersion
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityChart

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open AlgebraicGeometry.ComplexProjectiveSpace
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "pt[" v "]" => vectorToComplexPoint (n := 1) (v).val (v).property
/-- Two distinct interior points on one scaling orbit. -/
theorem seidelDualPair {D Q : Scheme.{0}} (σ : D ⟶ S) (q : Q ⟶ (P₁).left)
    (z : SeidelVector → (D ⟶ Q)) (hz : ∀ v, z v ≫ q = σ ≫ pt[v].left) :
    ∃ (v : SeidelVector) (u : ℂˣ), Disjoint (Set.range (z v)) (Set.range (z (scaleSecondCoordinate u v))) := by
  let v : SeidelVector := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
  let u := Units.mk0 (2 : ℂ) (by norm_num)
  let w := scaleSecondCoordinate u v
  let q₀ := pt[v]
  let q₁ := pt[w]
  have hne : q₀ ≠ q₁ := by
    intro h
    obtain ⟨e', he⟩ := projectiveLineCoordinateHomeomorph 1
    have heq : Projectivization.mk ℂ v.val v.property =
        Projectivization.mk ℂ w.val w.property := by
      apply e'.injective
      rw [he, he]
      exact h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    norm_num [v,w,u,scaleSecondCoordinate,Units.smul_def] at h0 h1
    norm_num [h0] at h1
  haveI : IsProper (ProjectiveSpace.toBase (Fin 2) S) := ProjectiveSpace.toBaseProper _ _
  haveI : Subsingleton ↥(Over.mk (𝟙 S)).left := by
    refine ⟨fun p q => ?_⟩
    change PrimeSpectrum (CommRingCat.of ℂ) at p q
    exact PrimeSpectrum.ext (by rw [Ideal.eq_bot_of_prime (I := p.asIdeal) (h := p.isPrime),
      Ideal.eq_bot_of_prime (I := q.asIdeal) (h := q.isPrime)])
  haveI : LocallyOfFiniteType (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  have hdisj01 : Disjoint (Set.range q₀.left) (Set.range q₁.left) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx0 hx1
    obtain ⟨a, ha⟩ := hx0
    obtain ⟨b, hb⟩ := hx1
    have hab : a = b := Subsingleton.elim a b
    subst hab
    have hpt : a = IsLocalRing.closedPoint ℂ := Subsingleton.elim a _
    have hEq : q₀.left a = q₁.left a := ha.trans hb.symm
    rw [hpt] at hEq
    have h0 : q₀.underlying = q₀.left (IsLocalRing.closedPoint ℂ) :=
      SpecToEquivOfLocalRing_apply_fst _ (CommRingCat.of ℂ) q₀.left
    have h1 : q₁.underlying = q₁.left (IsLocalRing.closedPoint ℂ) :=
      SpecToEquivOfLocalRing_apply_fst _ (CommRingCat.of ℂ) q₁.left
    exact hne (HodgeAtoms.complexPoint_eq_of_underlying_eq (by rw [h0, h1, hEq]))
  refine ⟨v,u,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  apply Set.disjoint_left.mp hdisj01 (show q (z v a) ∈ Set.range q₀.left from
    ⟨σ a,congrArg (fun f : D ⟶ _ => f a) (hz v).symm⟩)
  rw [← hb]
  exact ⟨σ b,congrArg (fun f : D ⟶ _ => f b) (hz w).symm⟩
end HodgeAtoms
