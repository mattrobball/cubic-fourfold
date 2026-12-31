module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Int.Parity
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel

public section
namespace HodgeAtoms.FormalRuling
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

variable {X A : Type*} [LinearOrder X] [Ring A] [SupercommutativeRing A]

/-- The weight and parity of an ordered monomial are the respective sums
with multiplicities, without any reordering of ring factors. -/
theorem graded_monomial_weight (wt d : X → ℤ) (t : X → A)
    (ht : ∀ j, t j ∈ SupercommutativeRing.grading (A := A) (wt j, d j))
    (m : X →₀ ℕ) :
    ((m.support.sort (· ≤ ·)).map fun j => t j ^ m j).prod ∈
      SupercommutativeRing.grading (A := A)
        (m.sum (fun i n => (n : ℤ) * wt i), (m.sum (fun i n => (n : ℤ) * d i) : ℤ)) := by
  let G := SupercommutativeRing.grading (A := A)
  let _ : GradedRing G := SupercommutativeRing.graded
  let e (i : X) := m i • (wt i, (d i : ZMod 2))
  have h : ((m.support.sort (· ≤ ·)).map fun j => t j ^ m j).prod ∈
      G ((m.support.sort (· ≤ ·)).map e).sum :=
    SetLike.list_prod_map_mem_graded _ e _ fun j _ => SetLike.pow_mem_graded _ (ht j)
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, ← Finset.sum_eq_multiset_sum] at h
  have he : ∑ i ∈ m.support, e i =
      (m.sum (fun i n => (n : ℤ) * wt i), ((m.sum (fun i n => (n : ℤ) * d i) : ℤ) : ZMod 2)) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      change (∑ i ∈ m.support, m i • wt i) = _
      simp only [Finsupp.sum, nsmul_eq_mul]
    · rw [Prod.snd_sum]
      change (∑ i ∈ m.support, m i • (d i : ZMod 2)) = _
      simp only [Finsupp.sum, nsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [he] at h
  exact h

/-- The bulk potential and the series with a fixed suffix of derivative
letters sum in the expected complete weight space at any small decaying
homogeneous point. -/
theorem hasSum_bulk_suffix [Algebra ℂ A] [Module ℚ A] [UniformSpace A] [IsUniformAddGroup A]
    (hb : ∀ U ∈ nhds (0 : A), ∃ J : Ideal A, J.IsTwoSided ∧
      IsOpen (J : Set A) ∧ (J : Set A) ⊆ U)
    (hg : ∀ a, IsComplete (SupercommutativeRing.grading (A := A) a : Set A))
    (hc : ∀ c : ℂ, algebraMap ℂ A c ∈ SupercommutativeRing.grading (A := A) (0, 0))
    (wt d : X → ℤ) (z : ℤ) (C : List X → A)
    (hC : ∀ w, C w ∈ SupercommutativeRing.grading (A := A) (z - (w.map wt).sum, 0))
    (heven : ∀ w, Odd (w.map d).sum → C w = 0)
    (t : X → A) (ht : ∀ j, t j ∈ SupercommutativeRing.grading (A := A) (wt j, d j))
    (hs : ∀ j, IsTopologicallyNilpotent (t j))
    (hf : ∀ U ∈ nhds (0 : A), {j | t j ∉ U}.Finite)
    (odd : X → Bool) (u : List X) :
    ∃ x ∈ SupercommutativeRing.grading (A := A) (z - (u.map wt).sum, -((u.map d).sum : ZMod 2)),
      HasSum (fun m : X →₀ ℕ => descendantBulkCoefficient odd m (fun w => C (w ++ u)) *
        ((m.support.sort (· ≤ ·)).map fun j => t j ^ m j).prod) x := by
  classical
  let G := SupercommutativeRing.grading (A := A)
  let _ : GradedRing G := SupercommutativeRing.graded
  refine hasSum_monomials hb _ (hg _) t hs hf _ ?_
  intro m
  by_cases hn : descendantBulkCoefficient odd m (fun w => C (w ++ u)) = 0
  · rw [hn, zero_mul]
    exact zero_mem _
  obtain ⟨w, hw, hnw⟩ := exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero _ _ _ hn
  have hm := (Multiset.coe_eq_coe.mpr (List.mem_permutations.mp
    (List.mem_toFinset.mp hw))).trans (Multiset.coe_toList _)
  have he : Even ((w ++ u).map d).sum :=
    not_not.mp fun h => hnw (heven _ (Int.not_even_iff_odd.mp h))
  rw [List.map_append, List.sum_append, sum_map_of_toMultiset_eq_int w m d hm] at he
  have hp := ZMod.intCast_eq_zero_iff_even.mpr he
  rw [Int.cast_add] at hp
  have hwgt := SetLike.GradedMul.mul_mem (bulk_suffix_weight hc odd wt z C hC u m)
    (graded_monomial_weight wt d t ht m)
  rw [Prod.mk_add_mk, zero_add, eq_neg_of_add_eq_zero_left hp,
    show z - (m.sum (fun i n => (n : ℤ) * wt i) + (u.map wt).sum) +
      m.sum (fun i n => (n : ℤ) * wt i) = z - (u.map wt).sum by omega] at hwgt
  exact hwgt

end HodgeAtoms.FormalRuling
