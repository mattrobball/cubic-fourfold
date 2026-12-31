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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.bulk_convergence
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.RingTheory.Ideal.Quotient.Basic
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- At any displacement, the bulk series and its first and second derivatives are summable. The graph is completed of weight two and each Hessian residue column is completed of the weight of its input letter. -/
theorem ruling_residue_bounds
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
    (by
        classical
        let grading := SupercommutativeRing.grading (A := R)
        letI : GradedRing grading := SupercommutativeRing.graded (A := R)
        let Index := ℕ ×ₗ I
        let F : (Index →₀ ℕ) → R := fun m => descendantBulkCoefficient
          (fun j : Index => decide (deg (ofLex j).2 % 2 = 1)) m C
        let Series := (Index →₀ ℕ) → R
        let Loop := ℤ → I → R
        let signDegree (a : I) : ZMod 2 := deg a
        let valid (m : Index →₀ ℕ) : Prop :=
          ∀ j : Index, signDegree j.2 = 1 → m j ≤ 1
        let D (j : Index) (f : Series) : Series := fun m =>
          let next := m + Finsupp.single j 1
          if valid next then
            let exponent := (signDegree j.2).val *
              m.sum (fun l e => if l < j then (signDegree l.2).val * e else 0)
            (-1 : R) ^ exponent * (m j + 1 : ℕ) * f next
          else 0
        let term (f : Series) (t : Loop) (m : Index →₀ ℕ) : R :=
          f m * ((m.support.sort (· ≤ ·)).map fun j => t j.1 j.2 ^ m j).prod
        let eval (f : Series) (t : Loop) : R := ∑' m, term f t m
        let z : Loop → Loop := fun v n a => v (n - 1) a
        let unit : Loop := fun n a => if n = 0 ∧ a = one then 1 else 0
        let ofWeight (w : ℤ × ZMod 2) (v : Loop) : Prop :=
          ∀ n a, v n a ∈ grading (w.1 - deg a - 2 * n, w.2 - signDegree a)
        let completed (v : Loop) : Prop :=
          (∀ U ∈ nhds (0 : R), {j : ℤ × I | v j.1 j.2 ∉ U}.Finite) ∧
          (∃ W : Finset (ℤ × ZMod 2), ∀ n a, v n a ∈
            ⨆ w ∈ W, grading (w.1 - deg a - 2 * n, w.2 - signDegree a))
        let small : Loop → Prop := fun v => ∀ n a, IsTopologicallyNilpotent (v n a)
        let pos : Loop → Loop := fun v n a => if n < 0 then 0 else v n a
        let P : Set Loop := {v | completed v ∧ pos v = v}
        let displacements : Set Loop := {t ∈ P | ofWeight (2, 0) t ∧ small t}
        let residue (f : Index → R) : Loop := fun n b =>
          if n < 0 then
            let k := (-n - 1).toNat
            ∑ a, algebraMap ℂ R (dual (Pi.single a 1) b) *
              (-1 : R) ^ (k + (signDegree a).val) * f (k, a)
          else 0
        let gradient (t : Loop) : Loop := residue fun j => eval (D j F) t
        let graph (t : Loop) : Loop := z unit + t + gradient t
        let second (t : Loop) (l : Index) : Loop := residue fun j => eval (D l (D j F)) t
        exact (∀ t ∈ displacements,
            Summable (term F t) ∧ (∀ j, Summable (term (D j F) t)) ∧
            (∀ j l, Summable (term (D l (D j F)) t)) ∧
            completed (graph t) ∧ ofWeight (2, 0) (graph t) ∧
            (∀ l : Index, completed (second t l) ∧
              ofWeight ((deg l.2 : ℤ) + 2 * (l.1 : ℤ), signDegree l.2) (second t l)))) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements residue gradient graph second
  classical
  let _ : GradedRing grading := SupercommutativeRing.graded (A := R)
  intro t ht
  have hb : ∀ U ∈ nhds (0 : R), ∃ J : Ideal R, J.IsTwoSided ∧
      IsOpen (J : Set R) ∧ (J : Set R) ⊆ U := by
    intro U hU
    obtain ⟨J, hJ, _, ho, hsub⟩ := hadm.1 U hU
    exact ⟨J, hJ, ho, hsub⟩
  have hg : ∀ w, IsComplete (grading w : Set R) := hadm.2.1
  have hc : ∀ c : ℂ, algebraMap ℂ R c ∈ grading (0, 0) := hadm.2.2.1
  have ht_fin : ∀ U ∈ nhds (0 : R), {j : ℤ × I | t j.1 j.2 ∉ U}.Finite := ht.1.1.1
  have ht_wt : ofWeight (2, 0) t := ht.2.1
  have ht_small : small t := ht.2.2
  let wt : Index → ℤ := fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)
  let odd : Index → Bool := fun j => decide (Odd (letterDeg deg j))
  let tIdx : Index → R := fun j => t (j.1 : ℤ) j.2
  have hd (j : Index) : letterDeg deg j = (deg (ofLex j).2 : ℤ) :=
    letterDeg_toLex deg (ofLex j).1 (ofLex j).2
  have hs (x : Index) : (letterDeg deg x : ZMod 2) = signDegree x.2 := by
    rw [hd, Int.cast_natCast]
    rfl
  have hodd_eq : (fun j : Index => decide (deg (ofLex j).2 % 2 = 1)) = odd := by
    funext j
    simp only [odd, hd, Int.odd_natCast, Nat.odd_iff]
  have hz2_neg : ∀ x : ZMod 2, -x = x := by decide
  have hz2_sub : ∀ x y : ZMod 2, x - y = x + y := by decide
  have htIdx_wt (j : Index) :
      tIdx j ∈ grading (wt j, (letterDeg deg j : ZMod 2)) := by
    have h := ht_wt (j.1 : ℤ) j.2
    have hpar : (0 : ZMod 2) - signDegree j.2 = (letterDeg deg j : ZMod 2) := by
      rw [zero_sub, hz2_neg, hs]
    rw [hpar] at h
    exact h
  have htIdx_small (j : Index) : IsTopologicallyNilpotent (tIdx j) :=
    ht_small (j.1 : ℤ) j.2
  have htIdx_fin (U : Set R) (hU : U ∈ nhds (0 : R)) : {j : Index | tIdx j ∉ U}.Finite := by
    refine (ht_fin U hU).preimage (f := fun j : Index => ((j.1 : ℤ), j.2))
      (Function.Injective.injOn ?_)
    intro x y hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    exact ofLex.injective (Prod.ext (Int.ofNat.inj h1) h2)
  have hF_eq (m : Index →₀ ℕ) :
      F m = descendantBulkCoefficient odd m (fun w => C (w ++ [])) := by
    simp only [F, hodd_eq, List.append_nil]
  have hDF_eq (j : Index) (m : Index →₀ ℕ) :
      D j F m = descendantBulkCoefficient odd m (fun w => C (w ++ [j])) := by
    have hbds := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [] j m
    dsimp only at hbds
    simp only [hs] at hbds
    dsimp only [D, valid]
    rw [hF_eq]
    exact hbds
  have hDDF_eq (l j : Index) (m : Index →₀ ℕ) :
      D l (D j F) m = descendantBulkCoefficient odd m (fun w => C (w ++ [l, j])) := by
    have hbds := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [j] l m
    dsimp only at hbds
    simp only [hs] at hbds
    have hDF_fun : D j F = fun m =>
        descendantBulkCoefficient odd m (fun w => C (w ++ [j])) := funext (hDF_eq j)
    rw [hDF_fun]
    dsimp only [D, valid]
    exact hbds
  have hSuffix (u : List Index) :
      ∃ x ∈ grading (6 - 2 * (N : ℤ) - (u.map wt).sum, -((u.map (letterDeg deg)).sum : ZMod 2)),
        HasSum (fun m : Index →₀ ℕ =>
          descendantBulkCoefficient odd m (fun w => C (w ++ u)) *
            ((m.support.sort (· ≤ ·)).map fun j => tIdx j ^ m j).prod) x :=
    hasSum_bulk_suffix hb hg hc wt (letterDeg deg) (6 - 2 * (N : ℤ)) C data.weight
      data.rel.even tIdx htIdx_wt htIdx_small htIdx_fin odd u
  have hSumF : Summable (term F t) := by
    obtain ⟨x, _, hx⟩ := hSuffix []
    have hfun : term F t = fun m =>
        descendantBulkCoefficient odd m (fun w => C (w ++ [])) *
          ((m.support.sort (· ≤ ·)).map fun j => tIdx j ^ m j).prod := by
      funext m; simp only [term, hF_eq, tIdx]
    rw [hfun]
    exact hx.summable
  have hD1 (j : Index) :
      eval (D j F) t ∈ grading (6 - 2 * (N : ℤ) - wt j, -signDegree j.2) ∧
      HasSum (term (D j F) t) (eval (D j F) t) := by
    obtain ⟨x, hx_mem, hx⟩ := hSuffix [j]
    have hfun : term (D j F) t = fun m =>
        descendantBulkCoefficient odd m (fun w => C (w ++ [j])) *
          ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod := by
      funext m; simp only [term, hDF_eq, tIdx]
    rw [← hfun] at hx
    have heq : eval (D j F) t = x := hx.tsum_eq
    rw [heq]
    refine ⟨?_, hx⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hs] at hx_mem
    exact hx_mem
  have hD2 (l j : Index) :
      eval (D l (D j F)) t ∈
        grading (6 - 2 * (N : ℤ) - (wt l + wt j), -(signDegree l.2 + signDegree j.2)) ∧
      HasSum (term (D l (D j F)) t) (eval (D l (D j F)) t) := by
    obtain ⟨x, hx_mem, hx⟩ := hSuffix [l, j]
    have hfun : term (D l (D j F)) t = fun m =>
        descendantBulkCoefficient odd m (fun w => C (w ++ [l, j])) *
          ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod := by
      funext m; simp only [term, hDDF_eq, tIdx]
    rw [← hfun] at hx
    have heq : eval (D l (D j F)) t = x := hx.tsum_eq
    rw [heq]
    refine ⟨?_, hx⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.cast_add, hs] at hx_mem
    exact hx_mem
  have hres_wt (w : ℤ × ZMod 2) (f : Index → R)
      (hf : ∀ (k : ℕ) (a : I), f (k, a) ∈ grading (w.1 + 2 - 2 * (N : ℤ) + (deg a : ℤ) + 2 * (k : ℤ),
        w.2 + signDegree a)) :
      ofWeight w (residue f) := by
    intro n b
    dsimp only [residue]
    split_ifs with hn
    · refine AddSubgroup.sum_mem _ fun a _ => ?_
      by_cases hda : dual (Pi.single a 1) b = 0
      · rw [hda, map_zero, zero_mul, zero_mul]
        exact zero_mem _
      · have hdeg := data.dual_degree a b hda
        have hk : (((-n - 1).toNat : ℕ) : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
        have hw1 : w.1 + 2 - 2 * (N : ℤ) + (deg a : ℤ) + 2 * (((-n - 1).toNat : ℕ) : ℤ) =
            w.1 - (deg b : ℤ) - 2 * n := by omega
        have hpar_eq : signDegree a = signDegree b := by
          have h0 : signDegree a + signDegree b = 0 := by
            change ((deg a : ZMod 2) + (deg b : ZMod 2)) = 0
            have h2 : (2 : ZMod 2) = 0 := by decide
            rw [← Nat.cast_add, hdeg, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
          have hz : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
          exact hz _ _ h0
        have hw2 : w.2 + signDegree a = w.2 - signDegree b := by
          rw [hpar_eq, hz2_sub]
        have hf' : f ((-n - 1).toNat, a) ∈
            grading (w.1 - (deg b : ℤ) - 2 * n, w.2 - signDegree b) := by
          rw [← hw1, ← hw2]
          exact hf (-n - 1).toNat a
        have hscalar : algebraMap ℂ R (dual (Pi.single a 1) b) *
            (-1 : R) ^ ((-n - 1).toNat + (signDegree a).val) ∈ grading (0, 0) := by
          have h1 : (-1 : R) ^ ((-n - 1).toNat + (signDegree a).val) =
              algebraMap ℂ R ((-1 : ℂ) ^ ((-n - 1).toNat + (signDegree a).val)) := by
            simp only [map_pow, map_neg, map_one]
          rw [h1, ← map_mul]
          exact hc _
        simpa only [Prod.mk_add_mk, zero_add] using SetLike.GradedMul.mul_mem hscalar hf'
    · exact zero_mem _
  have hgrad_wt : ofWeight (2, 0) (gradient t) := by
    refine hres_wt (2, 0) (fun j => eval (D j F) t) fun k a => ?_
    have h := (hD1 (k, a)).1
    have h1 : 6 - 2 * (N : ℤ) - wt (k, a) =
        (2 : ℤ) + 2 - 2 * (N : ℤ) + (deg a : ℤ) + 2 * (k : ℤ) := by
      change 6 - 2 * (N : ℤ) - (2 - (deg a : ℤ) - 2 * (k : ℤ)) = _
      omega
    have h2 : -signDegree a = (0 : ZMod 2) + signDegree a := by
      rw [zero_add, hz2_neg]
    rw [h1, h2] at h
    exact h
  have hsec_wt (l : Index) :
      ofWeight ((deg l.2 : ℤ) + 2 * (l.1 : ℤ), signDegree l.2) (second t l) := by
    refine hres_wt ((deg l.2 : ℤ) + 2 * (l.1 : ℤ), signDegree l.2)
      (fun j => eval (D l (D j F)) t) fun k a => ?_
    have h := (hD2 l (k, a)).1
    have h1 : 6 - 2 * (N : ℤ) - (wt l + wt (k, a)) =
        ((deg l.2 : ℤ) + 2 * (l.1 : ℤ)) + 2 - 2 * (N : ℤ) + (deg a : ℤ) + 2 * (k : ℤ) := by
      change 6 - 2 * (N : ℤ) - ((2 - (deg l.2 : ℤ) - 2 * (l.1 : ℤ)) +
        (2 - (deg a : ℤ) - 2 * (k : ℤ))) = _
      omega
    have h2 : -(signDegree l.2 + signDegree a) = signDegree l.2 + signDegree a := hz2_neg _
    rw [h1, h2] at h
    exact h
  have hz_wt : ofWeight (2, 0) (z unit) := by
    intro n a
    dsimp only [z, unit]
    split_ifs with hna
    · obtain ⟨hn1, ha1⟩ := hna
      have hn : n = 1 := by omega
      rw [hn, ha1]
      have hdeg1 : deg one = 0 := data.rel.deg_one
      have hw : ((2 : ℤ) - (deg one : ℤ) - 2 * 1, (0 : ZMod 2) - signDegree one) = (0, 0) := by
        apply Prod.ext
        · simp [hdeg1]
        · change (0 : ZMod 2) - (deg one : ZMod 2) = 0
          simp [hdeg1]
      rw [hw]
      simpa only [map_one] using hc 1
    · exact zero_mem _
  have hgraph_wt : ofWeight (2, 0) (graph t) :=
    fun n a => add_mem (add_mem (hz_wt n a) (ht_wt n a)) (hgrad_wt n a)
  have hSuffix_tail (p : List Index) (val : Index → R)
      (hval : ∀ j, HasSum (fun m : Index →₀ ℕ =>
        descendantBulkCoefficient odd m (fun w => C (w ++ (p ++ [j]))) *
          ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod) (val j))
      (J : Ideal R) [J.IsTwoSided] (ho : IsOpen (J : Set R)) :
      {j : Index | val j ∉ J}.Finite := by
    have hJ0 : (J : Set R) ∈ nhds (0 : R) := ho.mem_nhds J.zero_mem
    have hqJ (r : ℚ) (x : R) (hx : x ∈ J) : r • x ∈ J := by
      have he := map_rat_smul (LinearMap.toSpanSingleton ℂ R x) r (1 : ℂ)
      simp only [LinearMap.toSpanSingleton_apply, one_smul] at he
      rw [← he, Algebra.smul_def]
      exact J.mul_mem_left _ hx
    have hs_fin := finite_monomials_mod tIdx htIdx_small htIdx_fin J ho
    let s : Finset (Index →₀ ℕ) := hs_fin.toFinset
    have hcoeff_fin (m : Index →₀ ℕ) :
        {j : Index | descendantBulkCoefficient odd m (fun w => C (w ++ (p ++ [j]))) ∉ J}.Finite := by
      by_cases hr : ∃ i ∈ m.support, odd i = true ∧ 1 < m i
      · have hemp : {j : Index |
            descendantBulkCoefficient odd m (fun w => C (w ++ (p ++ [j]))) ∉ J} = ∅ := by
          ext j
          simp [descendantBulkCoefficient_of_repeated _ _ _ hr, J.zero_mem]
        rw [hemp]
        exact Set.finite_empty
      · let W : Finset (List Index) := m.toMultiset.toList.permutations.toFinset
        refine (W.finite_toSet.biUnion fun w _ => data.tail (w ++ p) J hJ0).subset ?_
        intro j hj
        by_contra hnot
        apply hj
        rw [descendantBulkCoefficient_eq_sum_words _ _ _ hr]
        refine hqJ _ _ (J.sum_mem fun w hw => hqJ _ _ ?_)
        have hw' : C ((w ++ p) ++ [j]) ∈ J := by
          by_contra hcj
          exact hnot (Set.mem_biUnion (Finset.mem_coe.mpr hw) hcj)
        simpa only [List.append_assoc] using hw'
    refine (s.finite_toSet.biUnion fun m _ => hcoeff_fin m).subset ?_
    intro j hj
    have hmod := hasSum_mod_open (hval j) J ho s fun m hm => by
      have hm' : ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod ∈ J := by
        by_contra hnm
        exact hm (hs_fin.mem_toFinset.mpr hnm)
      exact J.mul_mem_left _ hm'
    have hne : Ideal.Quotient.mk J (val j) ≠ 0 := by
      intro hz
      exact hj (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    by_contra hnot
    apply hne
    rw [hmod]
    refine Finset.sum_eq_zero fun m hm => Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    have hcm : descendantBulkCoefficient odd m (fun w => C (w ++ (p ++ [j]))) ∈ J := by
      by_contra hnc
      exact hnot (Set.mem_biUnion (Finset.mem_coe.mpr hm) hnc)
    exact Ideal.mul_mem_right _ J hcm
  have hres_fin (val : Index → R)
      (hval : ∀ (J : Ideal R) [J.IsTwoSided], IsOpen (J : Set R) →
        {j : Index | val j ∉ J}.Finite) :
      ∀ U ∈ nhds (0 : R), {x : ℤ × I | residue val x.1 x.2 ∉ U}.Finite := by
    intro U hU
    obtain ⟨J, hJ, _, ho, hsub⟩ := hadm.1 U hU
    have : J.IsTwoSided := hJ
    let T : Set Index := {j : Index | val j ∉ J}
    have hT : T.Finite := hval J ho
    refine ((hT.prod (Set.finite_univ (α := I))).image
      (fun p : Index × I => (-((p.1.1 : ℤ)) - 1, p.2))).subset ?_
    intro x hx
    have hxJ : residue val x.1 x.2 ∉ J := fun h => hx (hsub h)
    have hneg : x.1 < 0 := by
      by_contra hge
      exact hxJ (by simp [residue, hge, J.zero_mem])
    have hex : ∃ a : I, val ((-x.1 - 1).toNat, a) ∉ J := by
      by_contra hall
      push Not at hall
      apply hxJ
      simp only [residue, hneg, ↓reduceIte]
      exact J.sum_mem fun a _ => J.mul_mem_left _ (hall a)
    obtain ⟨a, ha⟩ := hex
    refine ⟨(((-x.1 - 1).toNat, a), x.2), ⟨ha, Set.mem_univ _⟩, ?_⟩
    apply Prod.ext
    · have hk : (((-x.1 - 1).toNat : ℕ) : ℤ) = -x.1 - 1 := Int.toNat_of_nonneg (by omega)
      change -(((-x.1 - 1).toNat : ℕ) : ℤ) - 1 = x.1
      omega
    · rfl
  have hgrad_fin : ∀ U ∈ nhds (0 : R), {x : ℤ × I | gradient t x.1 x.2 ∉ U}.Finite := by
    refine hres_fin (fun j => eval (D j F) t) fun J _ ho => ?_
    refine hSuffix_tail [] (fun j => eval (D j F) t) (fun j => ?_) J ho
    have h := (hD1 j).2
    have hfun : term (D j F) t = fun m =>
        descendantBulkCoefficient odd m (fun w => C (w ++ ([] ++ [j]))) *
          ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod := by
      funext m; simp only [term, hDF_eq, tIdx, List.nil_append]
    rwa [← hfun]
  have hsec_fin (l : Index) :
      ∀ U ∈ nhds (0 : R), {x : ℤ × I | second t l x.1 x.2 ∉ U}.Finite := by
    refine hres_fin (fun j => eval (D l (D j F)) t) fun J _ ho => ?_
    refine hSuffix_tail [l] (fun j => eval (D l (D j F)) t) (fun j => ?_) J ho
    have h := (hD2 l j).2
    have hfun : term (D l (D j F)) t = fun m =>
        descendantBulkCoefficient odd m (fun w => C (w ++ ([l] ++ [j]))) *
          ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod := by
      funext m; simp only [term, hDDF_eq, tIdx, List.singleton_append]
    rwa [← hfun]
  have hgraph_fin : ∀ U ∈ nhds (0 : R), {x : ℤ × I | graph t x.1 x.2 ∉ U}.Finite := by
    intro U hU
    obtain ⟨J, hJ, _, ho, hsub⟩ := hadm.1 U hU
    have hJ0 : (J : Set R) ∈ nhds (0 : R) := ho.mem_nhds J.zero_mem
    refine (((Set.finite_singleton ((1 : ℤ), one)).union (ht_fin J hJ0)).union
      (hgrad_fin J hJ0)).subset ?_
    intro x hx
    have hxJ : graph t x.1 x.2 ∉ J := fun h => hx (hsub h)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have hzJ : z unit x.1 x.2 ∈ J := by
      dsimp only [z, unit]
      split_ifs with hxa
      · exfalso
        exact h1 (Prod.ext (by omega) hxa.2)
      · exact J.zero_mem
    exact hxJ (J.add_mem (J.add_mem hzJ h2) h3)
  have hcomp_of_wt (w : ℤ × ZMod 2) (v : Loop) (hw : ofWeight w v) :
      ∃ W : Finset (ℤ × ZMod 2), ∀ n a, v n a ∈
        ⨆ w' ∈ W, grading (w'.1 - deg a - 2 * n, w'.2 - signDegree a) := by
    refine ⟨{w}, fun n a => ?_⟩
    simp only [Finset.mem_singleton, iSup_iSup_eq_left]
    exact hw n a
  exact ⟨hSumF, fun j => (hD1 j).2.summable, fun j l => (hD2 l j).2.summable,
    ⟨hgraph_fin, hcomp_of_wt (2, 0) (graph t) hgraph_wt⟩, hgraph_wt,
    fun l => ⟨⟨hsec_fin l, hcomp_of_wt _ (second t l) (hsec_wt l)⟩, hsec_wt l⟩⟩

end HodgeAtoms.FormalRuling

