module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_nilpotent
import HodgeAtoms.Nodes.«def».iritani.localized_degree_two_restriction
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda
import Mathlib.RingTheory.Nilpotent.Basic
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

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
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- Restrict a supported nilpotence relation to a target where the parameter
is invertible and the supported summand becomes a power of that parameter. -/
theorem masterRestrictionShiftCancel {H R : Type} [Ring H] [Algebra ℂ H] [Ring R]
    (ρ : H →+* R) (lam h x : H) (w c : ℂ) (N m n : ℕ) (z : R)
    (hc : c ≠ w) (hcentral : ∀ y, lam * y = y * lam)
    (hunit : IsUnit (ρ lam)) (hx : ρ x = ρ lam ^ N)
    (hm : (h - w • lam) ^ m * x = 0)
    (hz : ρ (h - c • lam) ^ n * z = 0) : z = 0 := by
  have hn : IsNilpotent (ρ (h - w • lam)) := by
    refine ⟨m, (hunit.pow N).mul_right_cancel ?_⟩
    rw [← hx, ← map_pow, ← map_mul, hm, map_zero, zero_mul]
  have hu : IsUnit (ρ ((w - c) • lam)) := by
    rw [Algebra.smul_def, map_mul]
    exact (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc.symm)).map
      (algebraMap ℂ H)).map ρ).mul hunit
  have hcomm : Commute (ρ (h - w • lam)) (ρ ((w - c) • lam)) := by
    apply Commute.map
    rw [Algebra.smul_def (w - c)]
    apply Commute.mul_right
    · exact (Algebra.commutes _ _).symm
    · exact (hcentral _).symm
  have huv := hn.isUnit_add_left_of_commute hu hcomm
  rw [← map_add, show (w - c) • lam + (h - w • lam) = h - c • lam by
    rw [sub_smul]; abel] at huv
  exact (huv.pow n).mul_left_cancel (hz.trans (mul_zero _).symm)

theorem masterRestriction_weight_separation :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (c : ℂ) (j : Fin 3),
      c ≠ masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) 1) →
      let h : H := DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) 2 ξ
      let t := Polynomial.C c * Polynomial.X
      let v : L[X, I] := (1 : A) ⊗ₜ[P] (Polynomial.C h : BorelLoopCohomologyRing F[X, I] ℂ) -
        algebraMap A L[X, I] (algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true : P) t))
      ∀ (n : ℕ) (z : L[X, I]), v ^ n * z = 0 →
      let y := masterBorelRestrictionHom X.over I g z
      (j = 0 → y.1 = 0) ∧ (j = 1 → y.2.1 = 0) ∧ (j = 2 → y.2.2 = 0) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro H ξ c j hc h t v n z hz y
  let lam := borelLambda F[X, I] ℂ
  let w := masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
    (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) 1)
  let inc : H →ₐ[ℂ] L[X, I] :=
    ((Algebra.TensorProduct.includeRight (R := P) («A» := A)
      (B := BorelLoopCohomologyRing F[X, I] ℂ)).restrictScalars ℂ).comp
        (Polynomial.CAlgHom (R := ℂ) («A» := H))
  have hinc : inc lam = localizedLambda F[X, I] := (localizedLambda_eq_tmul _).symm
  have hv : inc (h - c • lam) = v := by
    rw [map_sub, map_smul, hinc, localizedLambda_def]
    refine congrArg (inc h - ·) ?_
    unfold t
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      ← IsScalarTower.algebraMap_apply P A L[X, I], map_mul,
      ← Algebra.smul_def, IsScalarTower.algebraMap_smul P]
  obtain ⟨N,hN⟩ := masterComponentSupport_decomposition X I r hr hcodim g
  obtain ⟨x,hx,hs⟩ := hN 0 1 (by
    intro q hq
    rw [DirectSum.one_def]
    exact DirectSum.of_eq_of_ne _ _ _ hq)
  rw [mul_one] at hs
  obtain ⟨m,hm⟩ := masterComponentSupport_nilpotent X I r hr hcodim g
  let res := (masterBorelRestrictionHom X.over I g).toRingHom
  have sep {R : Type} [Ring R] (π : L[X, I] →+* R)
      (hπ : ∀ i : Fin 3, i ≠ j → π (inc (x i)) = 0) : π z = 0 := by
    let ρ := π.comp inc.toRingHom
    have he : ρ (x j) = ρ lam ^ N := by
      rw [← map_pow, show lam ^ N = ∑ i, x i from hs, map_sum,
        Finset.sum_eq_single j (fun i _ hi => show ρ (x i) = 0 from hπ i hi) (by simp)]
    have hu : IsUnit (ρ lam) := (show IsUnit (inc lam) by
      rw [hinc]; exact isUnit_localizedLambda _).map π
    refine masterRestrictionShiftCancel ρ lam h (x j) w c N m n (π z) hc
      (borelLambda_comm _ ℂ) hu he (hm ξ j _ (hx j).1) ?_
    change π (inc (h - c • lam)) ^ n * π z = 0
    rw [hv, ← map_pow, ← map_mul, hz, map_zero]
  have supp (i : Fin 3) := (mem_masterComponentSupport X I g i (x i)).mp (hx i).1
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · exact sep ((RingHom.fst _ _).comp res) (fun i hi => (supp i).1 (hj ▸ hi))
  · exact sep ((RingHom.fst _ _).comp ((RingHom.snd _ _).comp res))
      (fun i hi => (supp i).2.1 (hj ▸ hi))
  · exact sep ((RingHom.snd _ _).comp ((RingHom.snd _ _).comp res))
      (fun i hi => (supp i).2.2 (hj ▸ hi))


end HodgeAtoms
