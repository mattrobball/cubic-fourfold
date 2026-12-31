module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.geometric_borel_fs_unitarity_coeff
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

/-- An injection induces a bijection on decompositions of a finite exponent vector. -/
theorem sum_antidiagonal_mapDomain_injective {I J B : Type*} [DecidableEq I] [DecidableEq J] [AddCommMonoid B]
    (e : J → I) (he : Function.Injective e) (m : J →₀ ℕ)
    (F : ((I →₀ ℕ) × (I →₀ ℕ)) → B) :
    (∑ p ∈ Finset.antidiagonal (m.mapDomain e), F p) =
      ∑ q ∈ Finset.antidiagonal m, F (q.1.mapDomain e, q.2.mapDomain e) := by
  symm
  refine Finset.sum_bij (fun q _ => (q.1.mapDomain e, q.2.mapDomain e))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    exact Finsupp.mapDomain_add.symm.trans
      (congrArg (Finsupp.mapDomain e) (Finset.HasAntidiagonal.mem_antidiagonal.mp hq))
  · intro q _ r _ h
    exact Prod.ext (Finsupp.mapDomain_injective he (Prod.mk.inj h).1)
      (Finsupp.mapDomain_injective he (Prod.mk.inj h).2)
  · rintro ⟨u,v⟩ huv
    have h : u + v = m.mapDomain e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have hz (i : I) (hi : i ∉ Set.range e) : u i + v i = 0 := by
      rw [← Finsupp.add_apply, h, Finsupp.mapDomain_of_notMem_range m i hi]
    have hu := Finsupp.mapDomain_comapDomain e he u (by
      intro i hi
      by_contra hn
      exact Finsupp.mem_support_iff.mp hi (Nat.add_eq_zero_iff.mp (hz i hn)).1)
    have hv := Finsupp.mapDomain_comapDomain e he v (by
      intro i hi
      by_contra hn
      exact Finsupp.mem_support_iff.mp hi (Nat.add_eq_zero_iff.mp (hz i hn)).2)
    refine ⟨(u.comapDomain e he.injOn, v.comapDomain e he.injOn),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, Prod.ext hu hv⟩
    apply Finsupp.mapDomain_injective he
    rw [Finsupp.mapDomain_add]
    exact (congrArg₂ (· + ·) hu hv).trans h

/-- Restriction of a fundamental solution to a strictly ordered subfamily
of bulk coordinates, with arbitrary multiplicities. -/
theorem genusZeroFundamentalSolution_mapDomain_strictMono
    {A H D I J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder I] [LinearOrder J]
    (e : J → I) (he : StrictMono e)
    (B : H ≃ₗ[A] Module.Dual A H) (x : I → H) (o : I → Bool)
    (cor : D → ℕ → List H → Module.Dual A H)
    (a : H) (p : Bool) (d : D) (m : J →₀ ℕ) (k : ℕ) :
    genusZeroFundamentalSolution B x o cor a p d (m.mapDomain e) k =
      genusZeroFundamentalSolution B (x ∘ e) (o ∘ e) cor a p d m k := by
  have hz : m.mapDomain e = 0 ↔ m = 0 := by
    exact ⟨fun h => Finsupp.mapDomain_injective he.injective (h.trans Finsupp.mapDomain_zero.symm),
      fun h => by rw [h, Finsupp.mapDomain_zero]⟩
  have hc : (m.mapDomain e).toMultiset.toList.countP o = m.toMultiset.toList.countP (o ∘ e) := by
    rw [toMultiset_toList_countP_eq, toMultiset_toList_countP_eq, toMultiset_countP_mapDomain]
    rfl
  cases k with
  | zero => simp only [genusZeroFundamentalSolution_zero, hz]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ,
      descendantBulkCoefficient_mapDomain_strictMono e he, hc]
    simp only [hz, List.map_map]

/-- Selecting a strictly increasing family of equivariant bulk coordinates
preserves the full geometric coefficient identity. -/
theorem geometricBorelFSUnitarityCoeff_ordered
    {J : Type*} [LinearOrder J] (e : J → {a : ℕ // 0 < a}) (he : StrictMono e)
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
      (_hm : ∀ i, equivariantBulkOdd degreeW (e i) = true → m i ≤ 1) (N : ℕ),
      (∑ p ∈ Finset.antidiagonal d,
       ∑ q ∈ Finset.antidiagonal m,
       ∑ j₁ ∈ Finset.range (N + 1),
         let c₁ := genusZeroFundamentalSolution BW
           (equivariantBulkClass W (fun i => bW i) ∘ e) (equivariantBulkOdd degreeW ∘ e)
           corW (bW a) (decide (degreeW a % 2 = 1)) p.1 q.1 j₁
         let c₂ := genusZeroFundamentalSolution BW
           (equivariantBulkClass W (fun i => bW i) ∘ e) (equivariantBulkOdd degreeW ∘ e)
           corW (bW b) (decide (degreeW b % 2 = 1)) p.2 q.2 (N - j₁)
         let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
         let mulSign : ℤ :=
           bulkKoszulSign (fun i => if equivariantBulkOdd degreeW (e i) then 1 else 0) word.get
         let oddCount₂ := q.2.toMultiset.toList.countP (equivariantBulkOdd degreeW ∘ e)
         (-1 : Polynomial ℂ) ^ j₁ * (mulSign : Polynomial ℂ) *
           ∑ t : Fin (L + 1), (bW.repr c₁ t) *
             (-1 : Polynomial ℂ) ^ ((degreeW t % 2) * oddCount₂) *
             BW (bW t) c₂) =
        if N = 0 ∧ d = 0 ∧ m = 0 then BW (bW a) (bW b) else 0 := by
  intro HW DW ωW bW degreeW unitW homogeneousW BW corW hIn a b d m hm N
  let _ : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let _ : Finset.HasAntidiagonal DW := effectiveCurveAntidiagonal W.structureMap ωW
  have hm' : ∀ i, equivariantBulkOdd degreeW i = true → m.mapDomain e i ≤ 1 := by
    intro i hi
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [Finsupp.mapDomain_apply_of_injective he.injective]
      exact hm j hi
    · rw [Finsupp.mapDomain_of_notMem_range m i h]
      exact Nat.zero_le _
  have hz : m.mapDomain e = 0 ↔ m = 0 :=
    ⟨fun h => Finsupp.mapDomain_injective he.injective (h.trans Finsupp.mapDomain_zero.symm),
      fun h => by rw [h, Finsupp.mapDomain_zero]⟩
  have h := geometricBorelFSUnitarityCoeff W Aw hAw L bW degreeW unitW homogeneousW
    BW corW hIn a b d (m.mapDomain e) hm' N
  simp only [hz] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Eq.trans ?_ (sum_antidiagonal_mapDomain_injective e he.injective m _).symm
  refine Finset.sum_congr rfl fun q _ => ?_
  have hs : bulkKoszulSign (fun i => if equivariantBulkOdd degreeW i then 1 else 0)
      (((q.1.mapDomain e).toMultiset.sort (· ≤ ·) ++
        (q.2.mapDomain e).toMultiset.sort (· ≤ ·)).get) =
      bulkKoszulSign (fun j => if equivariantBulkOdd degreeW (e j) then 1 else 0)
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
