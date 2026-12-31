module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum.api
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


/-- The fixed-component side of the empty word is the sum without letters. -/
@[blueprint "HodgeAtoms.seidelWordFixedSum_nil"]
theorem seidelWordFixedSum_nil (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ)
      (d : MasterCurveCoordinate N₁[X.over]) (a b : H) (nb : ℕ),
      seidelWordFixedSum X I r hr hcodim g k B cor cls deg d a [] b nb =
        seidelEndFixedSum X I r hr hcodim g k B cor d a b := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor J _ cls deg d a b nb
  rw [seidelWordFixedSum_eq, seidelEndFixedSum_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finsum_eq_sum_of_support_subset
    (s := (seidelEffectiveCurveSplit_finite X I r hr hcodim g
      (d - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)).toFinset)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Set.Finite.mem_toFinset] at hp
    refine (if_pos hp).trans ?_
    haveI : IsEmpty (Fin ([] : List J).length) := inferInstanceAs (IsEmpty (Fin 0))
    have key : ∀ l m : List (Fin ([] : List J).length),
        (((-1 : ℤ) ^ (nb * ((m.map ([] : List J).get).map deg).sum) *
          bulkKoszulSign (fun i => (deg (([] : List J).get i) : ℤ)) (l ++ m).get : ℤ) : A) *
          seidelComponentForm X I r hr hcodim g k
            (borelWordSolution W[X, I] B cor p.1 ((l.map ([] : List J).get).map cls) a)
            (borelWordSolution W[X, I] B cor p.2 ((m.map ([] : List J).get).map cls) b) j =
          seidelComponentForm X I r hr hcodim g k
            (borelWordSolution W[X, I] B cor p.1 [] a)
            (borelWordSolution W[X, I] B cor p.2 [] b) j := by
      have hl : ∀ l : List (Fin ([] : List J).length), l = [] := fun l => by
        cases l with
        | nil => rfl
        | cons i _ => exact isEmptyElim i
      intro l m
      rw [hl l, hl m]
      have hs : bulkKoszulSign (fun i => (deg (([] : List J).get i) : ℤ))
          (([] : List (Fin ([] : List J).length)) ++ []).get = 1 := bulkKoszulSign_empty _ _
      rw [hs, mul_one, List.map_nil, List.map_nil, List.map_nil, List.sum_nil, Nat.mul_zero,
        pow_zero, Int.cast_one, one_mul]
    rw [Fintype.sum_eq_single (∅ : Finset (Fin ([] : List J).length))
      (fun U hU => (hU (Subsingleton.elim _ _)).elim)]
    exact key _ _
  · intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra h
    exact hp (if_neg h)

end HodgeAtoms
