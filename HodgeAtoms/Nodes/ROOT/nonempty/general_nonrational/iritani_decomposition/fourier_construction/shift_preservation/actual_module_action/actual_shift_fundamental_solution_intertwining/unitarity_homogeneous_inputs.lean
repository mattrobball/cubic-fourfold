module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_general_bulk
import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.repr_coeff_homogeneous
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import Mathlib.Tactic.Ring
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Homogeneous Borel classes have polynomial coordinates only at basis elements
of the matching parity. -/
theorem borel_repr_parity_of_homogeneous
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {N : ℕ}
    [Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ)]
    (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing Y ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i k, k ≠ deg i → (b i) k = 0)
    (hs : ∀ (p : Polynomial ℂ) (y : BorelCohomologyRing Y ℂ),
      p • y = Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p * y)
    (x : BorelCohomologyRing Y ℂ) (d : ℕ) (hx : ∀ k, k ≠ d → x k = 0)
    (i : Fin N) (hi : b.repr x i ≠ 0) :
    deg i % 2 = d % 2 := by
  have h : DirectSum.of _ d (x d) = x := by
    refine DirectSum.ext fun k => ?_
    by_cases hk : k = d
    · subst k; exact DirectSum.of_eq_same _ _
    · rw [DirectSum.of_eq_of_ne _ _ _ hk, hx _ hk]
  have hd := borelCohomologyRing_repr_coeff_eq_zero_of_homogeneous b deg hb hs
    (x d) i (b.repr x i).natDegree (by
      rw [h, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hi)
  omega

/-- A linear functional vanishes at a vector if it vanishes at each basis
element in the support of the vector. -/
theorem zero_on_basis_support {R H K : Type*} [CommSemiring R] [AddCommMonoid H]
    [Module R H] [Fintype K] (b : Module.Basis K R H) (x : H) (F : H → R)
    (ha : ∀ a c, F (a + c) = F a + F c)
    (hs : ∀ (r : R) a, F (r • a) = r * F a)
    (hz : ∀ i, b.repr x i ≠ 0 → F (b i) = 0) : F x = 0 := by
  let L : H →ₗ[R] R := { toFun := F, map_add' := ha, map_smul' := hs }
  change L x = 0
  rw [← b.sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases h : b.repr x i = 0
  · rw [h, zero_mul]
  · exact mul_eq_zero_of_right _ (hz i h)

/-- Away from the identity exponent the unitarity sum vanishes for
homogeneous inputs and arbitrary homogeneous bulk insertions. -/
theorem geometricBorelFSUnitarityCoeff_homogeneous_inputs
    {J : Type*} [LinearOrder J]
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (Aw : InvertibleSheaf W.scheme) (hAw : IsAmple W.scheme Aw)
    (L : ℕ) :
    let HW := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let DW := effectiveNumericalCurveClasses W.structureMap
    let ωW : AmpleRealDivisorClass W.scheme :=
      ⟨1, one_pos, fun _ => Aw, fun _ => hAw, fun _ => 1, fun _ => one_pos⟩
    letI : Finset.HasAntidiagonal DW := effectiveCurveAntidiagonal W.structureMap ωW
    ∀ (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
      (degreeW : Fin (L + 1) → ℕ) (_unitW : bW 0 = 1)
      (_homogeneousW : ∀ j k, k ≠ degreeW j → (bW j) k = 0)
      (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
      (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
      (_hIn : GeometricBorelFundamentalSolutionInputs W BW corW)
      (a b : HW) (na nb : ℕ) (_ha : ∀ k, k ≠ na → a k = 0) (_hb : ∀ k, k ≠ nb → b k = 0) (d : DW) (m : J →₀ ℕ)
      (_hne : ¬(d = 0 ∧ m = 0)) (N : ℕ) (deg : J → ℕ)
      (_hm : ∀ i, Odd (deg i) → m i ≤ 1) (x : J → HW)
      (_hx : ∀ i k, k ≠ deg i → x i k = 0),
      let o := fun i => decide (Odd (deg i))
      (∑ p ∈ Finset.antidiagonal d,
       ∑ q ∈ Finset.antidiagonal m,
       ∑ j₁ ∈ Finset.range (N + 1),
         let c₁ := genusZeroFundamentalSolution BW
           x o
           corW a (decide (na % 2 = 1)) p.1 q.1 j₁
         let c₂ := genusZeroFundamentalSolution BW
           x o
           corW b (decide (nb % 2 = 1)) p.2 q.2 (N - j₁)
         let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
         let mulSign : ℤ :=
           bulkKoszulSign (fun i => if o i then 1 else 0) word.get
         let oddCount₂ := q.2.toMultiset.toList.countP o
         (-1 : Polynomial ℂ) ^ j₁ * (mulSign : Polynomial ℂ) *
           ∑ t : Fin (L + 1), (bW.repr c₁ t) *
             (-1 : Polynomial ℂ) ^ ((degreeW t % 2) * oddCount₂) *
             BW (bW t) c₂) =
        0 := by
  intro HW DW ωW bW degreeW unitW homogeneousW BW corW hIn a b na nb ha hb d m hne N deg hm x hx
  let _ : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let _ : Finset.HasAntidiagonal DW := effectiveCurveAntidiagonal W.structureMap ωW


  let o := fun i => decide (Odd (deg i))
  have hp := borel_repr_parity_of_homogeneous bW degreeW homogeneousW (fun _ _ => rfl)
  have hslot := geometricBorelCorrelator_slot_linear W BW corW hIn
  have hadd := genusZeroFundamentalSolution_add BW x o corW
    (fun d k => hslot.1 d k [])
  have hsmul := genusZeroFundamentalSolution_smul BW x o corW
    (fun d k => hslot.2 d k [])
  let S := fun a b : HW =>
      (∑ p ∈ Finset.antidiagonal d,
       ∑ q ∈ Finset.antidiagonal m,
       ∑ j₁ ∈ Finset.range (N + 1),
         let c₁ := genusZeroFundamentalSolution BW
           x o
           corW a (decide (na % 2 = 1)) p.1 q.1 j₁
         let c₂ := genusZeroFundamentalSolution BW
           x o
           corW b (decide (nb % 2 = 1)) p.2 q.2 (N - j₁)
         let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
         let mulSign : ℤ :=
           bulkKoszulSign (fun i => if o i then 1 else 0) word.get
         let oddCount₂ := q.2.toMultiset.toList.countP o
         (-1 : Polynomial ℂ) ^ j₁ * (mulSign : Polynomial ℂ) *
           ∑ t : Fin (L + 1), (bW.repr c₁ t) *
             (-1 : Polynomial ℂ) ^ ((degreeW t % 2) * oddCount₂) *
             BW (bW t) c₂)
  refine zero_on_basis_support bW a (fun y => S y b) ?_ ?_ ?_
  · intro y z
    simp only [S, hadd, map_add, Finsupp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  · intro r y
    simp only [S, hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  intro i hi
  refine zero_on_basis_support bW b (S (bW i)) ?_ ?_ ?_
  · intro y z
    simp only [S, hadd, map_add, mul_add, Finset.sum_add_distrib]
  · intro r y
    simp only [S, hsmul, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  intro j hj
  have h := geometricBorelFSUnitarityCoeff_general_bulk W Aw hAw L bW degreeW unitW
    homogeneousW BW corW hIn i j d m N o (fun k hk => hm k (of_decide_eq_true hk)) x
    (fun k t ht => decide_eq_decide.mpr (by
      rw [Nat.odd_iff, Nat.odd_iff, hp (x k) (deg k) (hx k) t ht]))
  rw [ite_eq_right (fun hh => hne hh.2), hp a na ha i hi, hp b nb hb j hj] at h
  exact h

end HodgeAtoms
