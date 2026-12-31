module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct Manifold ContDiff BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "LocH(" V ")" => (HomogeneousParameterLocalization ℂ) ⊗[ℚ] OrdinaryCohomologyRing (An(V)) ℚ

local notation "Index" => {a : ℕ // 0 < a}

/-- Evaluation of a section correlator at an integer pair is the sum at parameter one of the rank-one geometric primary polynomials for the restricted insertions, given a finite enumeration of its effective section classes. -/
theorem seidelSection_restrict {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))))
    (support : Finset (effectiveNumericalCurveClasses E.variety.structureMap))
    (hs : ∀ ε, ε ∈ support ↔ E.IsSectionClass ε sec) (c₁ c₂ : ℤ) :
      letI := E.action
      letI := E.pointsAction
      letI := E.pointsAction_continuousSMul
      let ins := fun i => E.classes (v.get i)
      letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X E.variety.over :=
        Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
      letI := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
      letI := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
      ∃ values : effectiveNumericalCurveClasses E.variety.structureMap → Polynomial ℂ,
        (∀ ε ∈ support, IsGeometricBorelDescendantValue E.variety v.length ε
          (fun i => torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over) (ins i))
          (fun _ => 0) (values ε)) ∧
        MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) (E.sectionCorrelator sec v) =
          ∑ ε ∈ support, (values ε).eval 1 := by
  classical
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  let ins := fun i => E.classes (v.get i)
  let val (ε : effectiveNumericalCurveClasses E.variety.structureMap) :=
    torusGromovWitten E.variety E.isLoopTorusAction v.length ε ins
  let ev := MvPolynomial.aeval (R := ℂ) (fun i : Bool => if i then Polynomial.C (c₁ : ℂ) * Polynomial.X
    else Polynomial.C (c₂ : ℂ) * Polynomial.X)
  refine ⟨fun ε => ev (val ε), ?_, ?_⟩
  · intro ε _
    exact (isTorusGromovWittenValue_iff _ _ _ _ _).mp
      (isTorusGromovWittenValue_torusGromovWitten E.variety E.isLoopTorusAction v.length ε ins) c₁ c₂
  · have hcomp : (Polynomial.aeval (R := ℂ) (1 : ℂ)).comp ev =
        MvPolynomial.aeval (R := ℂ) (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp [ev]
    unfold SeidelVariety.sectionCorrelator
    rw [finsum_eq_sum_of_support_subset _ (s := support), map_sum]
    · refine Finset.sum_congr rfl fun ε hε => ?_
      rw [if_pos ((hs ε).mp hε)]
      have hh := DFunLike.congr_fun hcomp (val ε)
      simp only [AlgHom.comp_apply, Polynomial.aeval_def, Polynomial.eval₂_at_one, MvPolynomial.aeval_eq_eval] at hh
      exact hh.symm
    · intro ε he
      apply (hs ε).mpr
      by_contra hn
      exact he (if_neg hn)

end HodgeAtoms
