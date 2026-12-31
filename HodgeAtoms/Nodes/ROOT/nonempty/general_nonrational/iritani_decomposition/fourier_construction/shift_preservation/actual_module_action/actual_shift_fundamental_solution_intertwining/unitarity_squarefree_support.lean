module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_squarefree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_ordered_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import Mathlib.Data.Finset.Sort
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

/-- Squarefree unitarity on a possibly infinite label set, by enumerating the active slots. -/
theorem geometricBorelFSUnitarityCoeff_squarefree_support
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
      (_hm : ∀ i, m i ≤ 1) (N : ℕ) (o : J → Bool) (x : J → HW)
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

  let e : Fin m.support.card → J := m.support.orderEmbOfFin rfl
  have he : StrictMono e := (m.support.orderEmbOfFin rfl).strictMono
  let v := Finsupp.comapDomain e m he.injective.injOn
  have hv : v.mapDomain e = m := Finsupp.mapDomain_comapDomain e he.injective m
    (Finset.range_orderEmbOfFin m.support rfl).symm.subset
  have hv1 (i : Fin m.support.card) : v i = 1 := by
    have hi : e i ∈ m.support := Finset.orderEmbOfFin_mem m.support rfl i
    have hn := Finsupp.mem_support_iff.mp hi
    have hu := hm (e i)
    change m (e i) = 1
    omega
  have hz : v = 0 ↔ m = 0 := by
    constructor
    · intro h
      exact hv.symm.trans (by rw [h, Finsupp.mapDomain_zero])
    · intro h
      apply Finsupp.mapDomain_injective he.injective
      exact (hv.trans h).trans Finsupp.mapDomain_zero.symm
  have h := geometricBorelFSUnitarityCoeff_squarefree W Aw hAw L bW degreeW unitW
    homogeneousW BW corW hIn a b d v hv1 N (o ∘ e) (x ∘ e) (fun i => hx (e i))
  simp only [hz] at h
  have transfer (F : ((J →₀ ℕ) × (J →₀ ℕ)) → Polynomial ℂ) :
      (∑ q ∈ Finset.antidiagonal m, F q) =
        ∑ q ∈ Finset.antidiagonal v, F (q.1.mapDomain e, q.2.mapDomain e) := by
    have hh := sum_antidiagonal_mapDomain_injective e he.injective v F
    rw [hv] at hh
    exact hh
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Eq.trans (transfer _) ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  have hs : bulkKoszulSign (fun i => if o i then 1 else 0)
      (((q.1.mapDomain e).toMultiset.sort (· ≤ ·) ++
        (q.2.mapDomain e).toMultiset.sort (· ≤ ·)).get) =
      bulkKoszulSign (fun j => if o (e j) then 1 else 0)
        ((q.1.toMultiset.sort (· ≤ ·) ++ q.2.toMultiset.sort (· ≤ ·)).get) := by
    rw [bulkQDETRRCrossSign, bulkQDETRRCrossSign]
    congr 1
    rw [Finsupp.sum_mapDomain_index_inj he.injective]
    refine Finsupp.sum_congr fun i _ => ?_
    congr 1
    rw [Finsupp.sum_mapDomain_index_inj he.injective]
    refine Finsupp.sum_congr fun j _ => ?_
    simp only [he.lt_iff_lt]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  simp only [hs, genusZeroFundamentalSolution_mapDomain_strictMono e he,
    toMultiset_toList_countP_eq, toMultiset_countP_mapDomain, Function.comp_apply]

end HodgeAtoms
