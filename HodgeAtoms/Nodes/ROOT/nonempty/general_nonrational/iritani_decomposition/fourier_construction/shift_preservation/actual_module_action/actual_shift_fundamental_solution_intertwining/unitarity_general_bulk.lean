module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_squarefree_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_polarization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_position_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
import Mathlib.Data.Finsupp.Weight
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

/-- Coefficient unitarity for arbitrary parity-supported bulk insertions, including repeated even labels. -/
theorem geometricBorelFSUnitarityCoeff_general_bulk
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
      (a b : Fin (L + 1)) (d : DW) (m : J →₀ ℕ)
      (N : ℕ) (o : J → Bool) (_hm : ∀ i, o i = true → m i ≤ 1) (x : J → HW)
      (_hx : ∀ i j, bW.repr (x i) j ≠ 0 → decide (Odd (degreeW j)) = o i),
      (∑ p ∈ Finset.antidiagonal d,
       ∑ q ∈ Finset.antidiagonal m,
       ∑ j₁ ∈ Finset.range (N + 1),
         let c₁ := genusZeroFundamentalSolution BW
           x o
           corW (bW a) (decide (degreeW a % 2 = 1)) p.1 q.1 j₁
         let c₂ := genusZeroFundamentalSolution BW
           x o
           corW (bW b) (decide (degreeW b % 2 = 1)) p.2 q.2 (N - j₁)
         let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
         let mulSign : ℤ :=
           bulkKoszulSign (fun i => if o i then 1 else 0) word.get
         let oddCount₂ := q.2.toMultiset.toList.countP o
         (-1 : Polynomial ℂ) ^ j₁ * (mulSign : Polynomial ℂ) *
           ∑ t : Fin (L + 1), (bW.repr c₁ t) *
             (-1 : Polynomial ℂ) ^ ((degreeW t % 2) * oddCount₂) *
             BW (bW t) c₂) =
        if N = 0 ∧ d = 0 ∧ m = 0 then BW (bW a) (bW b) else 0 := by
  intro HW DW ωW bW degreeW unitW homogeneousW BW corW hIn a b d m N o hm x hx
  let _ : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let _ : Finset.HasAntidiagonal DW := effectiveCurveAntidiagonal W.structureMap ωW

  obtain ⟨n, e, v, hv, he, ho⟩ := bulk_ordered_slots o m hm
  have hv' (i : Fin n) : v i ≤ 1 := (hv i).le
  have hz : v = 0 ↔ m = 0 := by
    rw [← he, ← Finsupp.degree_eq_zero_iff (v.mapDomain e), Finsupp.degree_mapDomain,
      Finsupp.degree_eq_zero_iff]
  have h := geometricBorelFSUnitarityCoeff_squarefree_support W Aw hAw L bW degreeW unitW
    homogeneousW BW corW hIn a b d v hv' N (o ∘ e) (x ∘ e) (fun i => hx (e i))
  simp only [hz] at h
  have hfac : (m.prod fun _ k => k.factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hfac : (↑(m.prod fun _ k => k.factorial) : Polynomial ℂ) ≠ 0)
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  have hrhs : (m.prod fun _ k => k.factorial) •
      (if N = 0 ∧ d = 0 ∧ m = 0 then BW (bW a) (bW b) else 0) =
      (if N = 0 ∧ d = 0 ∧ m = 0 then BW (bW a) (bW b) else 0) := by
    split
    · next hh => simp [hh.2.2]
    · exact smul_zero _
  rw [hrhs, Finset.smul_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun p _ => ?_
  have transfer (F : ((J →₀ ℕ) × (J →₀ ℕ)) → Polynomial ℂ) :
      (m.prod fun _ k => k.factorial) • (∑ q ∈ Finset.antidiagonal m, F q) =
        ∑ q ∈ Finset.antidiagonal v,
          (((q.1.mapDomain e).prod fun _ k => k.factorial) *
           ((q.2.mapDomain e).prod fun _ k => k.factorial)) •
          F (q.1.mapDomain e, q.2.mapDomain e) := by
    rw [← he]
    exact (bulk_split_polarization e v hv' (fun a b => F (a,b))).symm
  refine Eq.trans (transfer _) ?_
  refine Finset.sum_congr rfl fun q hq => ?_
  have hsum : q.1 + q.2 = v := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have hvq (i : Fin n) : q.1 i ≤ 1 ∧ q.2 i ≤ 1 := by
    have hh := hv i
    rw [← hsum, Finsupp.add_apply] at hh
    omega
  have hmq (i : J) (hi : o i = true) : q.1.mapDomain e i ≤ 1 ∧ q.2.mapDomain e i ≤ 1 := by
    have hh := hm i hi
    rw [← he, ← hsum, Finsupp.mapDomain_add, Finsupp.add_apply] at hh
    omega
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [bulkKoszulSign_polarization e o ho,
    genusZeroFundamentalSolution_polarization e o ho q.1 (fun i => (hvq i).1)
      (fun i hi => (hmq i hi).1),
    genusZeroFundamentalSolution_polarization e o ho q.2 (fun i => (hvq i).2)
      (fun i hi => (hmq i hi).2)]
  simp only [toMultiset_toList_countP_eq, toMultiset_countP_mapDomain, Function.comp_apply,
    map_nsmul, Finsupp.nsmul_apply]
  simp only [nsmul_eq_mul, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

end HodgeAtoms
