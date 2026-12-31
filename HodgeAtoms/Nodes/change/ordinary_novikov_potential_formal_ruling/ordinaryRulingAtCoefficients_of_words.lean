module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ordinary_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.sorted
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.RingTheory.Ideal.Quotient.Basic
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_displacement
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_primary
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_parametrization
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_unique
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- Over a Hausdorff uniform supercommutative complex algebra with a basis of open homogeneous two-sided ideals, complete weight spaces, degree zero scalars and square-zero homogeneous odd elements, the bulk potential of topological word data satisfies the normalized ordinary ruling at those coefficients. -/
theorem ordinaryRulingAtCoefficients_of_words
    {I : Type} [Fintype I] [LinearOrder I] {R : Type} [Ring R] [Algebra ℂ R]
    [SupercommutativeRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [T2Space R] [Module ℚ R]
    {one : I} {deg : I → ℕ} {N : ℕ} {g : I → I → ℂ}
    {dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)} {C : List (ℕ ×ₗ I) → R}
    (data : TopologicalWordData one deg N g dual C)
    (hadm :
      let grading := SupercommutativeRing.grading (A := R)
      letI : GradedRing grading := SupercommutativeRing.graded (A := R)
      (∀ U ∈ nhds (0 : R), ∃ J : Ideal R, J.IsTwoSided ∧ J.IsHomogeneous grading ∧
        IsOpen (J : Set R) ∧ (J : Set R) ⊆ U) ∧
      (∀ w, IsComplete (grading w : Set R)) ∧
      (∀ c : ℂ, algebraMap ℂ R c ∈ grading (0, 0)) ∧
      (∀ w x, x ∈ grading (w, 1) → x * x = 0)) :
    OrdinaryRulingAtCoefficients one deg N dual (fun m =>
      descendantBulkCoefficient (fun j : ℕ ×ₗ I => decide (deg (ofLex j).2 % 2 = 1)) m C) := by
  classical
  have hd (j : ℕ ×ₗ I) : letterDeg deg j = (deg (ofLex j).2 : ℤ) :=
    letterDeg_toLex deg (ofLex j).1 (ofLex j).2
  rw [ordinaryRulingAtCoefficients_iff]
  refine ⟨hadm.2.2.1, data.rel.deg_one, data.dual_degree, data.dual_symm, ?_, ?_, ?_,
    ruling_displacement data hadm, ruling_primary data hadm,
    ruling_parametrization data hadm, ruling_unique data hadm⟩
  · intro m
    have hw := bulk_suffix_weight hadm.2.2.1 (fun j : ℕ ×ₗ I => decide (deg (ofLex j).2 % 2 = 1))
        (fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))
        (6 - 2 * (N : ℤ)) C data.weight [] m
    simp only [List.append_nil, List.map_nil, List.sum_nil, add_zero] at hw
    exact hw
  · intro m h
    have hv := bulk_invalid_or_odd (letterDeg deg) C data.rel.even m
    simp only [hd, Int.cast_natCast, Int.odd_natCast, Nat.odd_iff] at hv
    simp only [Nat.odd_iff] at h
    exact hv h
  · intro m hm
    let odd := fun j : ℕ ×ₗ I => decide (deg (ofLex j).2 % 2 = 1)
    change IsTopologicallyNilpotent (descendantBulkCoefficient odd m C)
    by_cases hr : ∃ j ∈ m.support, odd j = true ∧ 1 < m j
    · rw [descendantBulkCoefficient_of_repeated _ _ _ hr]
      exact IsTopologicallyNilpotent.zero
    push Not at hr
    rw [descendantBulkCoefficient_eq_sorted odd C ?_ m hr, smul_smul]
    · have hs := data.small (m.toMultiset.sort (· ≤ ·)) (by
        rw [Multiset.length_sort, Finsupp.card_toMultiset]; exact hm)
      generalize (_ * _ : ℚ) = r
      have he := map_rat_smul (LinearMap.toSpanSingleton ℂ R
        (C (m.toMultiset.sort (· ≤ ·)))) r (1 : ℂ)
      simp only [LinearMap.toSpanSingleton_apply, one_smul] at he
      rw [← he, Algebra.smul_def]
      apply tendsto_def.mpr
      intro U hU
      obtain ⟨J,hJ,_,ho,hsub⟩ := hadm.1 U hU
      let _ := hJ
      let f := Ideal.Quotient.mk J
      have hc := Commute.map (Algebra.commutes (R := ℂ) (A := R) (r • (1 : ℂ))
        (C (m.toMultiset.sort (· ≤ ·)))) f
      unfold IsTopologicallyNilpotent at hs
      obtain ⟨k,hk⟩ := (hs.eventually (p := fun x => x ∈ J)
        (ho.mem_nhds (show (0 : R) ∈ (J : Set R) from J.zero_mem))).exists
      obtain ⟨l,hl⟩ := hc.isNilpotent_mul_left ⟨k, by
        rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hk⟩
      filter_upwards [eventually_ge_atTop l] with n hn
      apply hsub
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_pow, map_mul]
      exact pow_eq_zero_of_le hn hl
    · intro l x y s
      rw [data.rel.symm]
      simp only [hd, Int.odd_natCast, Nat.odd_iff, odd, decide_eq_true_eq]
      split <;> simp

end HodgeAtoms.FormalRuling
