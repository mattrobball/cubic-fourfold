module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.split_fibre_infinity_stage_perm
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_symmetry

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ



variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
  (action : IsLoopTorusAction V)

local notation "H₂[" V "]" => torusBorelCohomology Bool (ComplexPoint (V).over)
local notation "GW[" V ", " a "]" => fun (δ : effectiveNumericalCurveClasses (V).structureMap)
  (v : List H₂[V]) => torusGromovWitten V a v.length δ v.get

/-- Two insertion lists of the same length give the same invariant after normalization. -/
theorem gwWord_normalize (δ : effectiveNumericalCurveClasses V.structureMap) (v : List H₂[V])
    (m : ℕ) (hm : v.length = m) :
    torusGromovWitten V action v.length δ v.get =
      torusGromovWitten V action m δ (fun i => v[i.val]'(by rw [hm]; exact i.isLt)) := by
  subst m
  rfl

/-- Swapping adjacent homogeneous insertions in a list, with integer degrees. -/
theorem torusGromovWitten_list_adjacent_swap_int (δ : effectiveNumericalCurveClasses V.structureMap)
    (pre post : List H₂[V]) (x y : H₂[V]) (a b : ℤ)
    (hx : x ∈ torusBorelDegree Bool (ComplexPoint V.over) a)
    (hy : y ∈ torusBorelDegree Bool (ComplexPoint V.over) b)
    (hpre : ∀ z ∈ pre, ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint V.over) ((n : ℕ) : ℤ))
    (hpost : ∀ z ∈ post, ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint V.over) ((n : ℕ) : ℤ)) :
    GW[V, action] δ (pre ++ y :: x :: post) =
      (-1 : P) ^ (a.natAbs * b.natAbs) * GW[V, action] δ (pre ++ x :: y :: post) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · obtain ⟨na, rfl⟩ : ∃ n : ℕ, ((n : ℕ) : ℤ) = a := ⟨a.toNat, Int.toNat_of_nonneg ha⟩
      obtain ⟨nb, rfl⟩ : ∃ n : ℕ, ((n : ℕ) : ℤ) = b := ⟨b.toNat, Int.toNat_of_nonneg hb⟩
      simp only [Int.natAbs_natCast]
      rw [Nat.mul_comm]
      exact torusGromovWitten_list_swap V action δ pre post y x nb na hy hx
    · have hy0 : y = 0 := torusBorelDegree_eq_zero_of_neg V (lt_of_not_ge hb) hy
      show torusGromovWitten V action (pre ++ y :: x :: post).length δ (pre ++ y :: x :: post).get =
        (-1 : P) ^ (a.natAbs * b.natAbs) *
          torusGromovWitten V action (pre ++ x :: y :: post).length δ (pre ++ x :: y :: post).get
      rw [hy0, torusGromovWitten_list_zero V action δ pre (x :: post)]
      have e3 : pre ++ x :: (0 : H₂[V]) :: post = (pre ++ [x]) ++ (0 : H₂[V]) :: post := by
        simp [List.append_assoc]
      rw [e3, torusGromovWitten_list_zero V action δ (pre ++ [x]) post, mul_zero]
  · have hx0 : x = 0 := torusBorelDegree_eq_zero_of_neg V (lt_of_not_ge ha) hx
    show torusGromovWitten V action (pre ++ y :: x :: post).length δ (pre ++ y :: x :: post).get =
      (-1 : P) ^ (a.natAbs * b.natAbs) *
        torusGromovWitten V action (pre ++ x :: y :: post).length δ (pre ++ x :: y :: post).get
    rw [hx0]
    have e1 : pre ++ y :: (0 : H₂[V]) :: post = (pre ++ [y]) ++ (0 : H₂[V]) :: post := by
      simp [List.append_assoc]
    rw [e1, torusGromovWitten_list_zero V action δ (pre ++ [y]) post]
    rw [torusGromovWitten_list_zero V action δ pre (y :: post), mul_zero]

end HodgeAtoms
