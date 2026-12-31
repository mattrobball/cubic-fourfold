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
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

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


theorem borelWordSolution_single_recursion :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (p : D[X, I]),
      let h : H := DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) 2 ξ
      (∀ e f : D[X, I], e + f = p → ∀ b : H,
        B.symm (cor e 0 [b, h]) = if e = 0 then h * b else 0) →
      ∀ b : H, algebraMap P L[X, I] (MvPolynomial.X false) *
        borelWordSolution W[X, I] B cor p [h] b =
        borelWordSolution W[X, I] B cor p [] (h * b) := by
  intro H B cor hin ξ p h hprod b
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) H := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  obtain ⟨ωW⟩ := smoothProjectiveComplexVariety_exists_ample W[X, I]
  letI : Finset.HasAntidiagonal D[X, I] :=
    effectiveCurveAntidiagonal (W[X, I]).structureMap ωW
  have hadd : ∀ (q : D[X, I]) (w : List H) (x y : H),
      borelWordSolution W[X, I] B cor q w (x + y) =
        borelWordSolution W[X, I] B cor q w x + borelWordSolution W[X, I] B cor q w y :=
    fun q w x y =>
      (borelWordSolution_linear W[X, I] action B cor hin q w x y (0 : Polynomial ℂ)).1
  have hSzero : ∀ (q : D[X, I]) (w : List H),
      borelWordSolution W[X, I] B cor q w 0 = 0 := by
    intro q w
    have e := hadd q w 0 0
    rw [add_zero] at e
    exact add_eq_left.mp e.symm
  have hof0 : ∀ (n : ℕ) (β : (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] n : Type))
      (q : ℕ), q ≠ n →
      (DirectSum.of (fun k : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) n β) q = 0 := by
    intro n β q hq
    rw [DirectSum.of_apply]
    exact dif_neg (fun h2 => hq h2.symm)
  have hh0 : ∀ q : ℕ, q ≠ 2 → h q = 0 := fun q hq => hof0 2 ξ q hq
  have hcls : ∀ (j : Unit) (q : ℕ), q ≠ (fun _ => 2) j → (fun _ => h) j q = 0 :=
    fun _j q hq => hh0 q hq
  have hcompl : (∅ : Finset (Fin 0))ᶜ = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i _
    exact Fin.elim0 i
  have hcomplL : (∅ : Finset (Fin ([] : List Unit).length))ᶜ = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i _
    exact Fin.elim0 i
  have hsortEmpty : (∅ : Finset (Fin 0)).sort (· ≤ ·) = [] := Finset.sort_empty _
  have hsortEmptyL : (∅ : Finset (Fin ([] : List Unit).length)).sort (· ≤ ·) = [] :=
    Finset.sort_empty _
  have hsortCompl : (∅ : Finset (Fin 0))ᶜ.sort (· ≤ ·) = [] := by
    rw [hcompl]
    exact Finset.sort_empty _
  have hsortComplL : (∅ : Finset (Fin ([] : List Unit).length))ᶜ.sort (· ≤ ·) = [] := by
    rw [hcomplL]
    exact Finset.sort_empty _
  have hsign0 : ∀ (w : Fin 0 → ℤ) (l : List (Fin 0)), bulkKoszulSign w l.get = 1 := by
    intro w l
    cases l with
    | nil => exact bulkKoszulSign_empty w _
    | cons a _tl => exact Fin.elim0 a
  induction b using DirectSum.induction_on with
  | zero =>
    simp only [mul_zero, hSzero]
  | of n β =>
    have hb : ∀ q : ℕ, q ≠ n →
        (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) n β) q = 0 :=
      fun q hq => hof0 n β q hq
    have hrec := borelWordSolution_recursion W[X, I] action B cor hin
      (fun _ => h) (fun _ => 2) hcls _ n hb p () []
    simp only [List.map_nil] at hrec
    rw [hrec]
    have hmem : (0, p) ∈ Finset.antidiagonal p := by simp
    rw [Finset.sum_eq_single_of_mem (0, p) hmem]
    swap
    · intro pair hpair hne
      have hsum : pair.1 + pair.2 = p := Finset.mem_antidiagonal.mp hpair
      have he0 : pair.1 ≠ 0 := by
        intro he
        apply hne
        have hf : pair.2 = p := by
          rw [he, zero_add] at hsum
          exact hsum
        exact Prod.ext he hf
      apply Finset.sum_eq_zero
      intro U _
      have hU : U = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i _ => Fin.elim0 i
      subst hU
      simp only [hsortEmpty, hsortEmptyL, hsortCompl, hsortComplL, List.length_nil,
        List.map_nil, List.append_nil, bulkKoszulSign_empty, hsign0, one_zsmul]
      rw [hprod pair.1 pair.2 hsum _, if_neg he0]
      simp [hsign0, hSzero]
    · rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin ([] : List Unit).length))
        (Finset.mem_univ _)]
      swap
      · intro U _ hU
        exfalso
        apply hU
        exact Finset.eq_empty_of_forall_notMem fun i _ => Fin.elim0 i
      · simp only [hsortEmpty, hsortEmptyL, hsortCompl, hsortComplL, List.length_nil,
          List.map_nil, List.append_nil, bulkKoszulSign_empty, hsign0, one_zsmul]
        rw [hprod 0 p (zero_add p) _]
        simp [hsign0]
  | add x y hx hy =>
    rw [hadd p [h] x y, mul_add, mul_add, hx, hy, hadd p [] (h * x) (h * y)]

end HodgeAtoms
