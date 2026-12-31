module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum_nil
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


/-- The divisor equation and the recursion for one letter of degree two, on the fixed-component side:
moving the letter to the two ends. -/
@[blueprint "HodgeAtoms.seidelEndFixedSum_one_letter"]
theorem seidelEndFixedSum_one_letter (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (a b : H) (na nb : ℕ),
      (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
      ∀ (d : MasterCurveCoordinate N₁[X.over]) (s : Finset D[X, I]),
      (∀ e p q : D[X, I], ∀ j, κ[e] + κ[p] + κ[q] =
        d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k → e ∈ s) →
      let h : H := DirectSum.of (fun i : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ
      let R := seidelEndFixedSum X I r hr hcodim g k B cor
      algebraMap P A (MvPolynomial.X false) *
          (algebraMap P A (MvPolynomial.C (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ d)) *
            R d a b) =
        ∑ e ∈ s, (R (d - κ[e]) (B.symm (cor e 0 [a, h])) b -
          R (d - κ[e]) a (B.symm (cor e 0 [b, h]))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin ξ a b na nb ha hb d s hs h R
  have hh : ∀ (_ : Fin 1) q, q ≠ 2 → h q = 0 := fun _ q hq => DirectSum.of_eq_of_ne _ _ _ hq
  have hrec := seidelWordFixedSum_recursion X I r hr hcodim g k hk B cor hin
    (J := Fin 1) (fun _ => h) (fun _ => 2) hh a b na nb ha hb d 0 [] s hs
  have div := seidelWordFixedSum_divisor X I r hr hcodim g k hk B cor hin ξ a b d nb
  have nil := seidelWordFixedSum_nil X I r hr hcodim g k B cor (fun _ : Fin 1 => h) (fun _ => 2)
  dsimp only at div hrec
  rw [nil] at div
  simp only [R]
  rw [← div]
  refine hrec.trans (Finset.sum_congr rfl fun e _ => ?_)
  haveI : IsEmpty (Fin ([] : List (Fin 1)).length) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Fintype.sum_eq_single (∅ : Finset (Fin ([] : List (Fin 1)).length))
    (fun U hU => (hU (Subsingleton.elim _ _)).elim)]
  have hl : ∀ l : List (Fin ([] : List (Fin 1)).length), l = [] := fun l => by
    cases l with
    | nil => rfl
    | cons i _ => exact isEmptyElim i
  let R' := seidelWordFixedSum X I r hr hcodim g k B cor (fun _ : Fin 1 => h) (fun _ => 2)
  have key : ∀ l m : List (Fin ([] : List (Fin 1)).length),
      (bulkKoszulSign (fun i => (((fun _ => 2 : Fin 1 → ℕ) (([] : List (Fin 1)).get i) : ℕ) : ℤ))
          (l ++ m).get : A) *
        (R' (d - κ[e]) (B.symm (cor e 0 (a :: h :: (l.map ([] : List (Fin 1)).get).map
            (fun _ => h)))) (m.map ([] : List (Fin 1)).get) b nb -
          (-1 : A) ^ (2 * ((l.map ([] : List (Fin 1)).get).map (fun _ => 2)).sum +
            nb * (2 + ((m.map ([] : List (Fin 1)).get).map (fun _ => 2)).sum)) *
            R' (d - κ[e]) a (l.map ([] : List (Fin 1)).get)
              (B.symm (cor e 0 (b :: h :: (m.map ([] : List (Fin 1)).get).map (fun _ => h))))
              (nb + 2 + ((m.map ([] : List (Fin 1)).get).map (fun _ => 2)).sum)) =
        seidelEndFixedSum X I r hr hcodim g k B cor (d - κ[e]) (B.symm (cor e 0 [a, h])) b -
          seidelEndFixedSum X I r hr hcodim g k B cor (d - κ[e]) a
            (B.symm (cor e 0 [b, h])) := by
    intro l m
    rw [hl l, hl m]
    have h1 : bulkKoszulSign
        (fun i => (((fun _ => 2 : Fin 1 → ℕ) (([] : List (Fin 1)).get i) : ℕ) : ℤ))
        (([] : List (Fin ([] : List (Fin 1)).length)) ++ []).get = 1 := bulkKoszulSign_empty _ _
    rw [h1, Int.cast_one, one_mul, List.map_nil, List.map_nil, List.map_nil, List.sum_nil,
      Nat.mul_zero, Nat.zero_add, Nat.add_zero, pow_mul', neg_one_sq, one_pow, one_mul]
    simp only [R']
    rw [nil, nil]
  exact key _ _

end HodgeAtoms
