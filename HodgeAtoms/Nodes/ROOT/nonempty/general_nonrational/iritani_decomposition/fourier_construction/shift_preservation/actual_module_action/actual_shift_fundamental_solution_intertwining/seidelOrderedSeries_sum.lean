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

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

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

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "P" => MvPolynomial Bool ℂ


/-- For homogeneous input, extracting a bulk monomial from ordered localized loops with the last-mark descendant expansions gives the corresponding fundamental solution coefficient, including the unstable constant. -/
theorem seidelOrderedSeries_sum :
    let Y := masterEquivariantTarget X I
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := masterTargetModObj g
    let D := effectiveNumericalCurveClasses Y.structureMap
    let odd := fun j => decide (degree j % 2 = 1)
    letI : Module ℚ L[X, I] := Module.compHom _ (algebraMap ℚ ℂ)
    let series (p : BorelCohomologyRing F[X, I] ℂ) (np : ℕ)
        (u : D → List Index → L[X, I]) :=
      let H := BorelCohomologyRing F[X, I] ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H
        (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
      ∃ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : D → ℕ → List H → Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs Y B cor ∧
        ∀ (q : D) (w : List Index),
        BorelLoopExpansionAtInfinity F[X, I] ℂ (u q w) fun i =>
          if i = 0 then (if q = 0 ∧ w = [] then p else 0)
          else if i < 0 ∧ ¬ (q = 0 ∧ w = []) then
            ((-1 : Polynomial ℂ) ^ (if np % 2 = 1 then w.countP odd else 0)) •
              B.symm (cor q ((-i).toNat - 1) (p :: w.map bulk))
          else 0
    ∀ (p : BorelCohomologyRing F[X, I] ℂ) (np : ℕ), (∀ i, i ≠ np → p i = 0) →
    ∀ (u : D → List Index → L[X, I]), series p np u →
    ∀ (q : D) (m : Index →₀ ℕ),
      descendantBulkCoefficient odd m (u q) =
        equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
          degree bulk hbulk q m (borelLoopToRational F[X, I] (Polynomial.C p)) := by
  intro Y Eff odd series p np hp u hu q m
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := masterTargetModObj g
  letI : Module ℚ L[X, I] := Module.compHom _ (algebraMap ℚ ℂ)
  let H := BorelCohomologyRing F[X, I] ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  obtain ⟨B, cor, geom, word⟩ := hu
  have hspec := equivariantFundamentalSolutionCoefficient_atInfinity Y
    (masterTarget_action_coordinates g) degree bulk hbulk q m
  have hsol := ((equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk q m _).mp
    hspec).2 B cor geom p np hp
  rw [borelLoopToRational_apply]
  refine borelLoopExpansionAtInfinity_eq_of_same F[X, I] ℂ ?_ hsol
  by_cases h0 : q = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [descendantBulkCoefficient_at_zero]
    refine Eq.mp (congrArg _ (funext fun i => ?_)) (word 0 [])
    rcases lt_trichotomy i 0 with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (-i).toNat = j + 1 := ⟨(-i).toNat - 1, by omega⟩
      simp [hi.ne, hi.le, hj, genusZeroFundamentalSolution_succ]
    · subst i
      simp [genusZeroFundamentalSolution_zero]
    · simp [hi.ne', not_le.mpr hi]
  let sign := (-1 : Polynomial ℂ) ^ (if np % 2 = 1 then m.toMultiset.toList.countP odd else 0)
  let read (i : ℤ) : Module.Dual (Polynomial ℂ) H →+ H :=
    if i < 0 then
      { toFun := fun x => sign • B.symm x
        map_zero' := by rw [map_zero, smul_zero]
        map_add' := by intro x y; rw [map_add, smul_add] }
    else 0
  let coeff (i : ℤ) (w : List Index) := cor q ((-i).toNat - 1) (p :: w.map bulk)
  suffices h : BorelLoopExpansionAtInfinity F[X, I] ℂ
      (descendantBulkCoefficient odd m (u q))
      (fun i => read i (descendantBulkCoefficient odd m (coeff i))) by
    refine Eq.mp (congrArg _ (funext fun i => ?_)) h
    rcases lt_trichotomy i 0 with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (-i).toNat = j + 1 := ⟨(-i).toNat - 1, by omega⟩
      simp [hi, hi.le, hj, genusZeroFundamentalSolution_succ, h0, read, coeff, sign, odd]
    · subst i
      simp [genusZeroFundamentalSolution_zero, h0, read]
    · simp [read, not_lt.mpr hi.le, not_le.mpr hi]
  have expand (w : List Index) (hw : List.Perm w m.toMultiset.toList) :
      BorelLoopExpansionAtInfinity F[X, I] ℂ (u q w) (fun i => read i (coeff i w)) := by
    have stable : ¬ (q = 0 ∧ w = []) := by
      rintro ⟨hq, rfl⟩
      apply h0
      refine ⟨hq, ?_⟩
      have hz : m.toMultiset = 0 := Multiset.card_eq_zero.mp (by
        rw [← Multiset.length_toList, ← hw.length_eq]; rfl)
      exact Finsupp.toMultiset_eq_iff.mp hz |>.trans (map_zero _)
    refine Eq.mp (congrArg _ (funext fun i => ?_)) (word q w)
    by_cases hi : i < 0
    · simp [hi, hi.ne, stable, read, coeff, sign, List.Perm.countP_eq odd hw]
    · simp [hi, stable, read]
  have extract {J : Type} [LinearOrder J] {V : Type} [AddCommGroup V] [Module ℚ V] {U : Type} [AddCommGroup U] [Module ℚ U]
      (odd : J → Bool) (m : J →₀ ℕ) (value : List J → V) (coeff : ℤ → List J → U)
      (test : V →+ LocalizedBorelLoopCohomology F[X, I] ℂ)
      (read : ℤ → U →+ BorelCohomologyRing F[X, I] ℂ)
      (expand : ∀ w : List J, List.Perm w m.toMultiset.toList →
        BorelLoopExpansionAtInfinity F[X, I] ℂ (test (value w)) (fun i => read i (coeff i w))) :
      BorelLoopExpansionAtInfinity F[X, I] ℂ (test (descendantBulkCoefficient odd m value))
        (fun i => read i (descendantBulkCoefficient odd m (coeff i))) := by
    classical
    let _ : Module ℚ (LocalizedBorelLoopCohomology F[X, I] ℂ) :=
      Module.compHom _ (algebraMap ℚ ℂ)
    let _ : Module ℚ (BorelCohomologyRing F[X, I] ℂ) :=
      Module.compHom _ (algebraMap ℚ ℂ)
    have scale (q : ℚ) (v : V) (a : ℤ → U)
        (h : BorelLoopExpansionAtInfinity F[X, I] ℂ (test v) (fun i => read i (a i))) :
        BorelLoopExpansionAtInfinity F[X, I] ℂ (test (q • v)) (fun i => read i (q • a i)) := by
      simp only [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℂ]
      exact borelLoopExpansionAtInfinity_smul F[X, I] ℂ (q : ℂ) h
    by_cases rep : ∃ j ∈ m.support, odd j = true ∧ 1 < m j
    · simp only [descendantBulkCoefficient_of_repeated odd m _ rep, map_zero]
      exact borelLoopExpansionAtInfinity_zero F[X, I] ℂ
    simp only [descendantBulkCoefficient_eq_sum_words odd m _ rep]
    let cnt := m.toMultiset.toList.countP odd
    let weight := fun w : List J => (-1 : ℚ) ^ (cnt * (cnt - 1) / 2 + monomialInversionCount odd w)
    refine scale _ _ (fun i => ∑ w ∈ m.toMultiset.toList.permutations.toFinset,
      weight w • coeff i w) ?_
    simp only [map_sum]
    refine borelLoopExpansionAtInfinity_sum F[X, I] ℂ m.toMultiset.toList.permutations.toFinset
      (fun w => test (weight w • value w)) (fun w i => read i (weight w • coeff i w)) ?_
    intro w hw
    exact scale (weight w) (value w) (fun i => coeff i w) (expand w (List.mem_permutations.mp (List.mem_toFinset.mp hw)))
  exact extract odd m (u q) coeff (AddMonoidHom.id _) read expand

end HodgeAtoms
