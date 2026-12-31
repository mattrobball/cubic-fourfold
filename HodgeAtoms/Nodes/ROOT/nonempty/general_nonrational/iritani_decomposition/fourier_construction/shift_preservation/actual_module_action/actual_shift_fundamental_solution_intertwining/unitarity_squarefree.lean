module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_ordered_bulk.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_ordered_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_bulk_slot
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import Mathlib.LinearAlgebra.Multilinear.Basic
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

/-- In a paired summand, a label occurring once in total appears on
one side only. The opposite side is independent of its insertion. -/
theorem fsUnit_pairing_slot
    {A H D I J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder I]
    (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H)
    (hcor : ∀ d k (l r : List H), IsLinearMap A (fun z => cor d k (l ++ z :: r)))
    (x : I → H) (o : I → Bool) (a b : H) (pa pb : Bool) (d e : D)
    (m n : I →₀ ℕ) (k l : ℕ) (i : I) (hi : m i + n i = 1)
    (basis : Module.Basis J A H) (t : J) (s : A) :
    IsLinearMap A fun z =>
      basis.repr (genusZeroFundamentalSolution B (Function.update x i z) o cor a pa d m k) t *
        s * B (basis t) (genusZeroFundamentalSolution B (Function.update x i z) o cor b pb e n l) := by
  have h₁ := genusZeroFundamentalSolution_bulk_slot B cor hcor x o a pa d m k i
  have h₂ := genusZeroFundamentalSolution_bulk_slot B cor hcor x o b pb e n l i
  by_cases hm : m i = 0
  · have hc := h₁.1 hm
    have hl := h₂.2 (by omega)
    constructor
    · intro u v
      simp only [hc, Function.update_eq_self, hl.map_add, map_add, mul_add]
    · intro c u
      simp only [hc, Function.update_eq_self, hl.map_smul, map_smul, smul_eq_mul]
      ring
  · have hc := h₂.1 (by omega)
    have hl := h₁.2 (by omega)
    constructor
    · intro u v
      simp only [hc, Function.update_eq_self, hl.map_add, map_add, Finsupp.add_apply, add_mul]
    · intro c u
      simp only [hc, Function.update_eq_self, hl.map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring

/-- Coefficientwise unitarity for arbitrary insertions of specified basis parity
when each bulk slot occurs once. The correlators need no permutation hypothesis. -/
theorem geometricBorelFSUnitarityCoeff_squarefree
    {n : ℕ}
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
      (a b : Fin (L + 1)) (d : DW) (m : Fin n →₀ ℕ)
      (_hm : ∀ i, m i = 1) (N : ℕ) (o : Fin n → Bool) (x : Fin n → HW)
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
  intro HW DW ωW bW degreeW unitW homogeneousW BW corW hIn a b d m hm N o x hx
  let _ : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let _ : Finset.HasAntidiagonal DW := effectiveCurveAntidiagonal W.structureMap ωW
  let F := fun x : Fin n → HW =>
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
             BW (bW t) c₂)
  have hslot := geometricBorelCorrelator_slot_linear W BW corW hIn
  have hcor : ∀ d k (l r : List HW), IsLinearMap (Polynomial ℂ)
      (fun z => corW d k (l ++ z :: r)) :=
    fun d k l r => ⟨fun u v => hslot.1 d k l u v r, fun c u => hslot.2 d k l c u r⟩
  have hsum {ι : Type} (s : Finset ι) (f : ι → HW → Polynomial ℂ)
      (h : ∀ j ∈ s, IsLinearMap (Polynomial ℂ) (f j)) :
      IsLinearMap (Polynomial ℂ) (fun z => ∑ j ∈ s, f j z) := by
    constructor
    · intro u v
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => (h j hj).map_add u v
    · intro c u
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj => (h j hj).map_smul c u
  have hmul (c : Polynomial ℂ) (f : HW → Polynomial ℂ) (h : IsLinearMap (Polynomial ℂ) f) :
      IsLinearMap (Polynomial ℂ) (fun z => c * f z) := by
    constructor
    · intro u v
      rw [h.map_add, mul_add]
    · intro r u
      rw [h.map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hlin (y : Fin n → HW) (i : Fin n) :
      IsLinearMap (Polynomial ℂ) (fun z => F (Function.update y i z)) := by
    dsimp only [F]
    refine hsum _ _ fun p _ => ?_
    refine hsum _ _ fun q hq => ?_
    have hq' : q.1 i + q.2 i = 1 := by
      rw [← Finsupp.add_apply, Finset.HasAntidiagonal.mem_antidiagonal.mp hq, hm i]
    refine hsum _ _ fun j _ => ?_
    refine hmul _ _ ?_
    refine hsum _ _ fun t _ => ?_
    exact fsUnit_pairing_slot BW corW hcor y o (bW a) (bW b)
      (decide (degreeW a % 2 = 1)) (decide (degreeW b % 2 = 1))
      p.1 p.2 q.1 q.2 j (N - j) i hq' bW t _
  let de : DecidableEq (Fin n) := inferInstance
  let M : MultilinearMap (RingHom.id (Polynomial ℂ)) (fun _ : Fin n => HW) (Polynomial ℂ) :=
    { toFun := F
      map_update_add' := by
        intro inst y i u v
        rw [Subsingleton.elim inst de]
        exact (hlin y i).map_add u v
      map_update_smul' := by
        intro inst y i c u
        rw [Subsingleton.elim inst de]
        exact (hlin y i).map_smul c u }
  by_cases h0 : N = 0 ∧ d = 0 ∧ m = 0
  · have hempty : IsEmpty (Fin n) := ⟨fun i => by
      have h := hm i
      rw [h0.2.2, Finsupp.zero_apply] at h
      contradiction⟩
    let e : Fin n → {i : ℕ // 0 < i} := fun i => isEmptyElim i
    have he : StrictMono e := by
      intro i
      exact isEmptyElim i
    have h := geometricBorelFSUnitarityCoeff_ordered e he W Aw hAw L bW degreeW unitW
      homogeneousW BW corW hIn a b d m (fun i _ => (hm i).le) N
    rw [show x = equivariantBulkClass W (fun j => bW j) ∘ e from funext fun i => isEmptyElim i,
      show o = equivariantBulkOdd degreeW ∘ e from funext fun i => isEmptyElim i]
    exact h
  rw [ite_eq_right h0]
  refine equivariantBulk_multilinear_zero_of_ordered W degreeW o bW M ?_ x hx
  intro e he hp
  have h := geometricBorelFSUnitarityCoeff_ordered e he W Aw hAw L bW degreeW unitW
    homogeneousW BW corW hIn a b d m (fun i _ => (hm i).le) N
  rw [ite_eq_right h0] at h
  have hop : equivariantBulkOdd degreeW ∘ e = o := funext hp
  simp only [hop, hp] at h
  exact h

end HodgeAtoms
