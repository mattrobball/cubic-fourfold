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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_inverse_completed
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_residue_bounds
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.bulk_convergence
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.def.iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.def.iritani.stationary_factorization.product_relations
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- The unit projected from the triangular inverse of the shifted unit is a normalized unit. -/
theorem ruling_unit_from_inverse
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
        let primaries : Set Loop := {τ ∈ displacements | ∀ n ≠ 0, ∀ a, τ n a = 0}
        let units : Set Loop := {v ∈ P | ofWeight (0, 0) v ∧ small (v - unit)}
        let residue (f : Index → R) : Loop := fun n b =>
          if n < 0 then
            let k := (-n - 1).toNat
            ∑ a, algebraMap ℂ R (dual (Pi.single a 1) b) *
              (-1 : R) ^ (k + (signDegree a).val) * f (k, a)
          else 0
        let gradient (t : Loop) : Loop := residue fun j => eval (D j F) t
        let graph (t : Loop) : Loop := z unit + t + gradient t
        let second (t : Loop) (l : Index) : Loop := residue fun j => eval (D l (D j F)) t
        let hessTerm (t v : Loop) (n : ℤ) (a : I) (l : Index) : R :=
          v l.1 l.2 * second t l n a
        let tangent (t v : Loop) : Loop :=
          v + fun n a => ∑' l, hessTerm t v n a l
        let solutionTerm (τ v : Loop) (n : ℤ) (a : I) (l : Index) : R :=
          v l.1 l.2 * second τ (0, l.2) (n - l.1) a
        let M (τ v : Loop) : Loop :=
          v + fun n a => ∑' l, solutionTerm τ v n a l
        let invCol (t : Loop) (l : Index) (n : ℤ) (a : I) :=
          if 0 ≤ n ∧ n < (l.1 : ℤ) then
            -second t (toLex (l.1 - n.toNat - 1, l.2)) (-1) a else 0
        let invTerm (t v : Loop) (n : ℤ) (a : I) (l : Index) :=
          v l.1 l.2 * invCol t l n a
        let inv (t v : Loop) : Loop := v + fun n a => ∑' l, invTerm t v n a l
        exact (∀ t ∈ displacements,
            let u := inv t (z unit + t)
            (fun n a => if n < 0 then 0 else u (n + 1) a) ∈ units)) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second hessTerm tangent
    solutionTerm M invCol invTerm inv t hτ
  classical
  let _ : GradedRing grading := SupercommutativeRing.graded (A := R)
  intro u
  let w : Loop := fun n a => if n < 0 then 0 else u (n + 1) a
  change w ∈ units
  -- basic ZMod 2 arithmetic
  have hz2_neg : ∀ x : ZMod 2, -x = x := by decide
  have hz2_par : ∀ x y : ZMod 2, (0 - x) + (x - y) = 0 - y := by decide
  have hz2_eq_of_sub : ∀ x y : ZMod 2, x - y = 0 → x = y := by decide
  have hz2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
  have hz2_zero_add : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  have hz2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  -- coefficients
  let wt : Index → ℤ := fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)
  let odd : Index → Bool := fun j => decide (Odd (letterDeg deg j))
  let tIdx : Index → R := fun j => t (j.1 : ℤ) j.2
  have hd (j : Index) : letterDeg deg j = (deg (ofLex j).2 : ℤ) :=
    letterDeg_toLex deg (ofLex j).1 (ofLex j).2
  have hs_par (x : Index) : (letterDeg deg x : ZMod 2) = signDegree x.2 := by
    rw [hd x]
    simp only [signDegree]
    exact Int.cast_natCast _
  have hodd_eq : (fun j : Index => decide (deg (ofLex j).2 % 2 = 1)) = odd := by
    funext j
    simp only [odd, hd, Int.odd_natCast, Nat.odd_iff]
  have hF_eq (m : Index →₀ ℕ) :
      F m = descendantBulkCoefficient odd m (fun w => C (w ++ [])) := by
    simp only [F, hodd_eq, List.append_nil]
  have hDF_eq (j : Index) (m : Index →₀ ℕ) :
      D j F m = descendantBulkCoefficient odd m (fun w => C (w ++ [j])) := by
    have hbds := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [] j m
    dsimp only at hbds
    simp only [hs_par] at hbds
    dsimp only [D, valid]
    rw [hF_eq]
    exact hbds
  have hDDF_eq (l j : Index) (m : Index →₀ ℕ) :
      D l (D j F) m = descendantBulkCoefficient odd m (fun w => C (w ++ [l, j])) := by
    have hbds := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [j] l m
    dsimp only at hbds
    simp only [hs_par] at hbds
    have hDF_fun : D j F = fun m =>
        descendantBulkCoefficient odd m (fun w => C (w ++ [j])) := funext (hDF_eq j)
    rw [hDF_fun]
    dsimp only [D, valid]
    exact hbds
  have htP : t ∈ P := hτ.1
  have ht_wt : ofWeight (2, 0) t := hτ.2.1
  have ht_small : small t := hτ.2.2
  have ht_comp := htP.1
  have ht_pos := htP.2
  obtain ⟨hSumF, hSumD, hSumDD, hGraphComp, hGraphWt, hs⟩ := ruling_residue_bounds data hadm t hτ
  -- t as a finite point modulo every open ideal
  have htIdx_wt (j : Index) :
      tIdx j ∈ grading (wt j, (letterDeg deg j : ZMod 2)) := by
    have h := ht_wt (j.1 : ℤ) j.2
    have hpar : (0 : ZMod 2) - signDegree j.2 = (letterDeg deg j : ZMod 2) := by
      rw [zero_sub, hz2_neg, hs_par]
    rw [hpar] at h
    exact h
  have htIdx_small (j : Index) : IsTopologicallyNilpotent (tIdx j) :=
    ht_small (j.1 : ℤ) j.2
  have htIdx_fin (U : Set R) (hU : U ∈ nhds (0 : R)) : {j : Index | tIdx j ∉ U}.Finite := by
    refine (ht_comp.1 U hU).preimage (f := fun j : Index => ((j.1 : ℤ), j.2))
      (Function.Injective.injOn ?_)
    intro x y hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    exact ofLex.injective (Prod.ext (Int.ofNat.inj h1) h2)
  -- list product powers
  have list_prod_pow_eq : ∀ {α : Type} {A : Type} [Monoid A] (n : ℕ) (l : List α) (v : α → A),
      ((l.map v).prod) ^ n = (((List.replicate n l).flatten).map v).prod := by
    intro α A _ n l v
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', List.replicate_succ, List.flatten_cons, List.map_append,
        List.prod_append, ih]
  have flatten_replicate_length : ∀ {α : Type} (n : ℕ) (l : List α),
      ((List.replicate n l).flatten).length = n * l.length := by
    intro α n l
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.add_mul, one_mul]
      omega
  -- properties of z unit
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
      simpa only [map_one] using hadm.2.2.1 1
    · exact zero_mem _
  have hz_comp : completed (z unit) := by
    constructor
    · intro U hU
      refine (Set.finite_singleton ((1 : ℤ), one)).subset ?_
      rintro ⟨n, a⟩ hn
      by_contra hne
      apply hn
      dsimp only [z, unit]
      have hnot : ¬ (n - 1 = 0 ∧ a = one) := by
        intro h
        exact hne (Prod.ext (by omega) h.2)
      rw [if_neg hnot]
      exact mem_of_mem_nhds hU
    · refine ⟨{(2, 0)}, fun n a => ?_⟩
      simp only [Finset.mem_singleton, iSup_iSup_eq_left]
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
        simpa only [map_one] using hadm.2.2.1 1
      · exact zero_mem _
  have hz_pos : pos (z unit) = z unit := by
    funext n a
    dsimp only [pos, z, unit]
    by_cases hn : n < 0
    · have hne : n - 1 ≠ 0 := by omega
      simp [hn, hne]
    · simp [hn]
  have hv0_comp : completed (z unit + t) := by
    constructor
    · intro U hU
      obtain ⟨J, hJtwo, hJhom, hJo, hJU⟩ := hadm.1 U hU
      haveI : J.IsTwoSided := hJtwo
      have hJnhds : (J : Set R) ∈ nhds (0 : R) := hJo.mem_nhds J.zero_mem
      refine ((hz_comp.1 (J : Set R) hJnhds).union (ht_comp.1 (J : Set R) hJnhds)).subset ?_
      rintro ⟨n, a⟩ hj
      change z unit n a + t n a ∉ U at hj
      by_cases hza : z unit n a ∈ J
      · right
        intro hta
        apply hj
        apply hJU
        exact J.add_mem hza hta
      · exact Or.inl hza
    · obtain ⟨Wz, hWz⟩ := hz_comp.2
      obtain ⟨Wt, hWt⟩ := ht_comp.2
      refine ⟨Wz ∪ Wt, fun n a => ?_⟩
      change z unit n a + t n a ∈
        ⨆ q ∈ Wz ∪ Wt, grading (q.1 - (deg a : ℤ) - 2 * n, q.2 - signDegree a)
      have hz_le : (⨆ q ∈ Wz, grading (q.1 - (deg a : ℤ) - 2 * n, q.2 - signDegree a)) ≤
          (⨆ q ∈ Wz ∪ Wt, grading (q.1 - (deg a : ℤ) - 2 * n, q.2 - signDegree a)) := by
        refine iSup_le fun q => iSup_le fun hq => ?_
        refine le_iSup₂_of_le q (Finset.mem_union_left Wt hq) le_rfl
      have ht_le : (⨆ q ∈ Wt, grading (q.1 - (deg a : ℤ) - 2 * n, q.2 - signDegree a)) ≤
          (⨆ q ∈ Wz ∪ Wt, grading (q.1 - (deg a : ℤ) - 2 * n, q.2 - signDegree a)) := by
        refine iSup_le fun q => iSup_le fun hq => ?_
        refine le_iSup₂_of_le q (Finset.mem_union_right Wz hq) le_rfl
      exact add_mem (hz_le (hWz n a)) (ht_le (hWt n a))
  have hv0_pos : pos (z unit + t) = z unit + t := by
    funext n a
    by_cases hn : n < 0
    · have hz0 : z unit n a = 0 := by
        have h := congrFun (congrFun hz_pos n) a
        dsimp only [pos] at h
        rw [if_pos hn] at h
        exact h.symm
      have ht0 : t n a = 0 := by
        have h := congrFun (congrFun ht_pos n) a
        dsimp only [pos] at h
        rw [if_pos hn] at h
        exact h.symm
      dsimp only [pos]
      rw [if_pos hn]
      change 0 = z unit n a + t n a
      rw [hz0, ht0, add_zero]
    · simp [pos, hn]
  have hv0P : z unit + t ∈ P := ⟨hv0_comp, hv0_pos⟩
  have hv0_wt : ofWeight (2, 0) (z unit + t) :=
    fun n a => add_mem (hz_wt n a) (ht_wt n a)
  have hinv := ruling_inverse_completed data hadm t hτ (z unit + t) hv0P
  have hinv_sum : ∀ n a, Summable (invTerm t (z unit + t) n a) := hinv.2.1
  have huP : u ∈ P := by
    change inv t (z unit + t) ∈ P
    exact hinv.2.2
  -- weight of u
  have hUwt : ofWeight (2, 0) u := by
    intro n a
    have hu_eq : u n a = (z unit + t) n a +
        ∑' l : Index, invTerm t (z unit + t) n a l := by
      dsimp only [u, inv]
      rfl
    rw [hu_eq]
    refine add_mem (hv0_wt n a) ?_
    let Wtarget : ℤ × ZMod 2 := (2 - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a)
    have hclosed : IsClosed (grading Wtarget : Set R) := (hadm.2.1 Wtarget).isClosed
    refine HasSum.mem hclosed (fun l => ?_) (hinv_sum n a).hasSum
    dsimp only [invTerm]
    by_cases hcol : invCol t l n a = 0
    · rw [hcol, mul_zero]
      exact zero_mem _
    · have hccond : 0 ≤ n ∧ n < (l.1 : ℤ) := by
        by_contra hnot
        apply hcol
        dsimp only [invCol]
        rw [if_neg hnot]
      let k : ℕ := l.1 - n.toNat - 1
      let L : Index := toLex (k, l.2)
      have hcol_eq : invCol t l n a = - second t L (-1) a := by
        dsimp only [invCol]
        rw [if_pos hccond]
      have hL1 : (k : ℤ) = (l.1 : ℤ) - n - 1 := by
        have hnt : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hccond.1
        dsimp only [k]
        omega
      have hsec := (hs L).2 (-1) a
      change second t L (-1) a ∈ grading
        ((deg L.2 : ℤ) + 2 * (k : ℤ) - (deg a : ℤ) - 2 * (-1),
          signDegree L.2 - signDegree a) at hsec
      have hv0_mem := hv0_wt (l.1 : ℤ) l.2
      have hL2 : L.2 = l.2 := rfl
      have hW_eq :
          ((2 - (deg l.2 : ℤ) - 2 * (l.1 : ℤ)) +
              ((deg L.2 : ℤ) + 2 * (k : ℤ) - (deg a : ℤ) - 2 * (-1)),
            ((0 : ZMod 2) - signDegree l.2) + (signDegree L.2 - signDegree a)) = Wtarget := by
        apply Prod.ext
        · dsimp only [Wtarget]
          rw [hL2, hL1]
          omega
        · dsimp only [Wtarget]
          rw [hL2]
          exact hz2_par _ _
      rw [hcol_eq]
      rw [← hW_eq]
      simpa only [Prod.mk_add_mk] using SetLike.GradedMul.mul_mem hv0_mem (neg_mem hsec)
  -- w is completed and positive
  have hw_pos : pos w = w := by
    funext n a
    dsimp only [pos, w]
    by_cases hn : n < 0 <;> simp [hn]
  have hw_comp : completed w := by
    constructor
    · intro U hU
      let φ : ℤ × I → ℤ × I := fun j => (j.1 + 1, j.2)
      have hφ : Function.Injective φ := by
        intro x y hxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
        exact Prod.ext (by omega) h2
      refine ((huP.1.1 U hU).preimage hφ.injOn).subset ?_
      rintro ⟨n, a⟩ hwj
      change w n a ∉ U at hwj
      have hn : ¬ n < 0 := by
        intro hn
        apply hwj
        dsimp only [w]
        rw [if_pos hn]
        exact mem_of_mem_nhds hU
      dsimp only [w] at hwj
      rw [if_neg hn] at hwj
      show φ (n, a) ∈ {j : ℤ × I | u j.1 j.2 ∉ U}
      dsimp only [φ]
      exact hwj
    · obtain ⟨W, hW⟩ := huP.1.2
      refine ⟨W.image (fun q : ℤ × ZMod 2 => (q.1 - 2, q.2)), fun n a => ?_⟩
      by_cases hn : n < 0
      · dsimp only [w]
        rw [if_pos hn]
        exact zero_mem _
      · dsimp only [w]
        rw [if_neg hn]
        have hmem := hW (n + 1) a
        have hle : (⨆ q ∈ W, grading (q.1 - (deg a : ℤ) - 2 * (n + 1), q.2 - signDegree a)) ≤
            (⨆ q ∈ W.image (fun q : ℤ × ZMod 2 => (q.1 - 2, q.2)),
              grading (q.1 - (deg a : ℤ) - 2 * n, q.2 - signDegree a)) := by
          refine iSup_le fun q => iSup_le fun hq => ?_
          refine le_iSup₂_of_le (q.1 - 2, q.2) (Finset.mem_image.mpr ⟨q, hq, rfl⟩) ?_
          have heq : q.1 - (deg a : ℤ) - 2 * (n + 1) =
              (q.1 - 2) - (deg a : ℤ) - 2 * n := by omega
          rw [heq]
        exact hle hmem
  have hw_wt : ofWeight (0, 0) w := by
    intro n a
    by_cases hn : n < 0
    · dsimp only [w]
      rw [if_pos hn]
      exact zero_mem _
    · dsimp only [w]
      rw [if_neg hn]
      have h := hUwt (n + 1) a
      have heq : (2 - (deg a : ℤ) - 2 * (n + 1), (0 : ZMod 2) - signDegree a) =
          (0 - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a) := by
        apply Prod.ext
        · omega
        · rfl
      rw [heq] at h
      exact h
  -- topological nilpotence of x from powers in open ideals
  have htn_of_pow (y : R)
      (hy : ∀ (J : Ideal R), J.IsTwoSided → IsOpen (J : Set R) → ∃ N, y ^ N ∈ J) :
      IsTopologicallyNilpotent y := by
    unfold IsTopologicallyNilpotent
    rw [tendsto_nhds]
    intro s hs h0
    obtain ⟨J, hJtwo, hJhom, hJo, hJs⟩ := hadm.1 s (hs.mem_nhds h0)
    haveI : J.IsTwoSided := hJtwo
    obtain ⟨N, hN⟩ := hy J hJtwo hJo
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
    have hp := Ideal.mul_mem_right (y ^ (m - N)) J hN
    rw [← pow_add, Nat.add_sub_of_le hm] at hp
    exact hJs hp
  have hw_small : small (w - unit) := by
    intro n a
    change IsTopologicallyNilpotent (w n a - unit n a)
    by_cases hn : n < 0
    · have hzero : w n a - unit n a = 0 := by
        dsimp only [w, unit]
        have hne : n ≠ 0 := by omega
        simp [hn, hne]
      rw [hzero]
      exact IsTopologicallyNilpotent.zero
    · have hx_eq : w n a - unit n a =
          t (n + 1) a + ∑' l : Index, invTerm t (z unit + t) (n + 1) a l := by
        have hu_eq : u (n + 1) a = (z unit + t) (n + 1) a +
            ∑' l : Index, invTerm t (z unit + t) (n + 1) a l := by
          dsimp only [u, inv]
          rfl
        have hzshift : z unit (n + 1) a = unit n a := by
          dsimp only [z]
          congr 2
          ring
        have hw_apply : w n a = u (n + 1) a := by
          dsimp only [w]
          rw [if_neg hn]
        rw [hw_apply, hu_eq]
        have h1 : (z unit + t) (n + 1) a = unit n a + t (n + 1) a := by
          change z unit (n + 1) a + t (n + 1) a = unit n a + t (n + 1) a
          rw [hzshift]
        rw [h1]
        abel
      let b : Index → R := fun l => tIdx l * invCol t l (n + 1) a
      have hz_unit_active : ∀ l : Index,
          0 ≤ ((n : ℤ) + 1) → ((n : ℤ) + 1) < (l.1 : ℤ) →
          z unit (l.1 : ℤ) l.2 = 0 := by
        intro l h0 hlt
        dsimp only [z, unit]
        have hne : (l.1 : ℤ) - 1 ≠ 0 := by omega
        simp [hne]
      have hterm_eq : ∀ l : Index, invTerm t (z unit + t) (n + 1) a l = b l := by
        intro l
        dsimp only [invTerm, b]
        by_cases hcol : invCol t l (n + 1) a = 0
        · rw [hcol, mul_zero, mul_zero]
        · by_cases hc : 0 ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 < (l.1 : ℤ)
          · have hz0 := hz_unit_active l hc.1 hc.2
            have hv0_eq : (z unit + t) (l.1 : ℤ) l.2 = tIdx l := by
              change (z unit (l.1 : ℤ) + t (l.1 : ℤ)) l.2 = tIdx l
              rw [Pi.add_apply, hz0, zero_add]
            rw [hv0_eq]
          · exfalso
            apply hcol
            dsimp only [invCol]
            rw [if_neg hc]
      have hsum_b : HasSum b (∑' l : Index, invTerm t (z unit + t) (n + 1) a l) := by
        exact (hinv_sum (n + 1) a).hasSum.congr_fun (fun l => (hterm_eq l).symm)
      let W : ℤ × ZMod 2 := (-2 * n - (deg a : ℤ), (0 : ZMod 2) - signDegree a)
      have hb_wt (l : Index) : b l ∈ grading W := by
        by_cases hc : 0 ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 < (l.1 : ℤ)
        · let k : ℕ := l.1 - ((n : ℤ) + 1).toNat - 1
          let L : Index := toLex (k, l.2)
          have hcol : invCol t l (n + 1) a = - second t L (-1) a := by
            dsimp only [invCol]
            rw [if_pos hc]
          have hz0 := hz_unit_active l hc.1 hc.2
          have hv0_eq : (z unit + t) (l.1 : ℤ) l.2 = tIdx l := by
            change (z unit (l.1 : ℤ) + t (l.1 : ℤ)) l.2 = tIdx l
            rw [Pi.add_apply, hz0, zero_add]
          have hL1 : (k : ℤ) = (l.1 : ℤ) - ((n : ℤ) + 1) - 1 := by
            have hnt : (((n : ℤ) + 1).toNat : ℤ) = (n : ℤ) + 1 :=
              Int.toNat_of_nonneg (by omega)
            dsimp only [k]
            omega
          have hsec := (hs L).2 (-1) a
          change second t L (-1) a ∈ grading
            ((deg L.2 : ℤ) + 2 * (k : ℤ) - (deg a : ℤ) - 2 * (-1),
              signDegree L.2 - signDegree a) at hsec
          have hv0_mem := hv0_wt (l.1 : ℤ) l.2
          have hL2 : L.2 = l.2 := rfl
          have hW_eq :
              ((2 - (deg l.2 : ℤ) - 2 * (l.1 : ℤ)) +
                  ((deg L.2 : ℤ) + 2 * (k : ℤ) - (deg a : ℤ) - 2 * (-1)),
                ((0 : ZMod 2) - signDegree l.2) + (signDegree L.2 - signDegree a)) = W := by
            apply Prod.ext
            · dsimp only [W]
              rw [hL2, hL1]
              omega
            · dsimp only [W]
              rw [hL2]
              exact hz2_par _ _
          dsimp only [b]
          rw [hcol, ← hv0_eq, ← hW_eq]
          simpa only [Prod.mk_add_mk] using SetLike.GradedMul.mul_mem hv0_mem (neg_mem hsec)
        · have hcol0 : invCol t l (n + 1) a = 0 := by
            dsimp only [invCol]
            rw [if_neg hc]
          dsimp only [b]
          rw [hcol0, mul_zero]
          exact zero_mem _
      have ht_mem : t (n + 1) a ∈ grading W := by
        have h := ht_wt (n + 1) a
        have heq : (2 - (deg a : ℤ) - 2 * ((n : ℤ) + 1),
            (0 : ZMod 2) - signDegree a) = W := by
          apply Prod.ext
          · dsimp only [W]
            omega
          · rfl
        rwa [heq] at h
      have hT_mem : (∑' l : Index, invTerm t (z unit + t) (n + 1) a l) ∈ grading W := by
        have hclosed : IsClosed (grading W : Set R) := (hadm.2.1 W).isClosed
        exact HasSum.mem hclosed hb_wt hsum_b
      have hx_mem : w n a - unit n a ∈ grading W := by
        rw [hx_eq]
        exact add_mem ht_mem hT_mem
      by_cases hodd : signDegree a = 1
      · have hW1 : W.2 = 1 := by
          dsimp only [W]
          rw [hodd]
          decide
        have hmem1 : w n a - unit n a ∈ grading (W.1, 1) := by
          have hW_eq : W = (W.1, 1) := Prod.ext rfl hW1
          rwa [hW_eq] at hx_mem
        have hsq : (w n a - unit n a) * (w n a - unit n a) = 0 :=
          hadm.2.2.2 W.1 (w n a - unit n a) hmem1
        exact IsNilpotent.isTopologicallyNilpotent ⟨2, by rw [pow_two, hsq]⟩
      · have heven : signDegree a = 0 := by
          rcases hz2_cases (signDegree a) with h | h
          · exact h
          · exact absurd h hodd
        have hW_even : W.2 = 0 := by
          dsimp only [W]
          rw [heven]
          decide
        refine htn_of_pow (w n a - unit n a) ?_
        intro J hJtwo ho
        haveI : J.IsTwoSided := hJtwo
        let B := R ⧸ J
        let f := Ideal.Quotient.mk J
        have hsmall_nil (z : R) (hz : IsTopologicallyNilpotent z) : IsNilpotent (f z) := by
          unfold IsTopologicallyNilpotent at hz
          have hJnhds : (J : Set R) ∈ nhds (0 : R) := ho.mem_nhds J.zero_mem
          obtain ⟨N, hN⟩ := (hz.eventually (p := fun x => x ∈ J) hJnhds).exists
          refine ⟨N, ?_⟩
          rw [← map_pow]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hN
        -- finite point reduction of t modulo J
        have ht_idxvt : ∀ j : Index, ∃ n0 : ℤ, tIdx j ∈ grading (n0, letterDeg deg j) :=
          fun j => ⟨wt j, htIdx_wt j⟩
        obtain ⟨_, s_t, K, _, htQ⟩ :=
          finitePoint_reduction deg tIdx ht_idxvt htIdx_small htIdx_fin J ho
        let P0 : ZMod 2 → AddSubgroup B := fun pa =>
          (⨆ n0 : ℤ, grading (n0, pa)).map f.toAddMonoidHom
        have hP0 : IsSuperParity P0 := by
          dsimp only [P0]
          exact superParity_image f
        have hmemP {x : R} {n0 : ℤ} {pa : ZMod 2}
            (hx : x ∈ grading (n0, pa)) : f x ∈ P0 pa := by
          dsimp only [P0]
          refine AddSubgroup.mem_map.mpr ⟨x, ?_, rfl⟩
          exact AddSubgroup.mem_iSup_of_mem (S := fun m : ℤ => grading (m, pa)) n0 hx
        have htIdx_P0 (j : Index) : f (tIdx j) ∈ P0 (letterDeg deg j) :=
          hmemP (htIdx_wt j)
        -- finite monomials modulo J
        have hmono_fin : {m : Index →₀ ℕ |
            ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod ∉ J}.Finite :=
          finite_monomials_mod tIdx htIdx_small htIdx_fin J ho
        let sM : Finset (Index →₀ ℕ) := hmono_fin.toFinset
        let mn : (Index →₀ ℕ) → R := fun m =>
          ((m.support.sort (· ≤ ·)).map fun i => tIdx i ^ m i).prod
        let sc : I → R := fun c =>
          algebraMap ℂ R (dual (Pi.single c 1) a) *
            (-1 : R) ^ (0 + (signDegree c).val)
        let cf : Index → Index → (Index →₀ ℕ) → R := fun L j m =>
          descendantBulkCoefficient odd m (fun w => C (w ++ [L, j]))
        have hsc_mem (c : I) : sc c ∈ grading (0, 0) := by
          dsimp only [sc]
          have h1 : (-1 : R) ^ (0 + (signDegree c).val) =
              algebraMap ℂ R ((-1 : ℂ) ^ (0 + (signDegree c).val)) := by
            simp only [map_pow, map_neg, map_one]
          rw [h1, ← map_mul]
          exact hadm.2.2.1 _
        -- term expansion of an eval modulo J
        have hterm_eval (L j : Index) :
            term (D L (D j F)) t = fun m : Index →₀ ℕ =>
              cf L j m * mn m := by
          funext m
          dsimp only [term, cf, mn, tIdx]
          rw [hDDF_eq L j m]
        have hEvalHasSum (L j : Index) :
            HasSum (fun m : Index →₀ ℕ => cf L j m * mn m)
              (eval (D L (D j F)) t) := by
          have h := (hSumDD j L).hasSum
          exact h.congr_fun (fun m => (congrFun (hterm_eval L j) m).symm)
        have hmod_eval (L j : Index) :
            f (eval (D L (D j F)) t) =
              ∑ m ∈ sM, f (cf L j m * mn m) := by
          refine hasSum_mod_open (hEvalHasSum L j) J ho sM ?_
          intro m hm
          have hprodJ : mn m ∈ J := by
            by_contra hnot
            exact hm (hmono_fin.mem_toFinset.mpr hnot)
          dsimp only [cf]
          exact Ideal.mul_mem_left J (descendantBulkCoefficient odd m
            (fun w => C (w ++ [L, j]))) hprodJ
        -- weight of a bulk coefficient
        have hcf_wt (L j : Index) (m : Index →₀ ℕ) :
            cf L j m ∈ grading (6 - 2 * (N : ℤ) -
              (m.sum (fun i n0 => (n0 : ℤ) * wt i) + ([L, j].map wt).sum), 0) := by
          exact bulk_suffix_weight hadm.2.2.1 odd wt (6 - 2 * (N : ℤ)) C data.weight [L, j] m
        -- monomial as a list product
        have hmn_eq (m : Index →₀ ℕ) :
            mn m = (((m.support.sort (· ≤ ·)).flatMap fun j =>
              List.replicate (m j) j).map tIdx).prod := by
          classical
          let l := m.support.sort (· ≤ ·)
          change (l.map fun i => tIdx i ^ m i).prod =
            ((l.flatMap fun j => List.replicate (m j) j).map tIdx).prod
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
              List.prod_append, List.map_replicate, List.prod_replicate]
            rw [ih]
        have hmn_nil (m : Index →₀ ℕ) (hm0 : m ≠ 0) : IsNilpotent (f (mn m)) := by
          classical
          let lm : List Index := (m.support.sort (· ≤ ·)).flatMap fun j =>
            List.replicate (m j) j
          have hmn_eq : mn m = (lm.map tIdx).prod := hmn_eq m
          have hfmn : f (mn m) = (lm.map (fun j => f (tIdx j))).prod := by
            rw [hmn_eq, map_list_prod]
            simp only [List.map_map]
            rfl
          have hlen_eq : lm.length = m.sum (fun _ e => e) := by
            dsimp only [lm]
            rw [List.length_flatMap]
            simp only [List.length_replicate]
            rw [Finsupp.sum]
            change (List.map (fun a => m a) (m.support.sort (· ≤ ·))).sum =
              ∑ a ∈ m.support, m a
            rw [Finset.sum_eq_multiset_sum]
            rw [← Finset.sort_eq (s := m.support) (r := (· ≤ ·))]
            rw [Multiset.map_coe, Multiset.sum_coe]
          have hpos : 0 < lm.length := by
            rw [hlen_eq]
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm0
            have hjpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            exact lt_of_lt_of_le hjpos
              (Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj)
          refine ⟨K, ?_⟩
          rw [hfmn, list_prod_pow_eq (α := Index) (A := B) K lm (fun j => f (tIdx j))]
          apply htQ.nil
          rw [flatten_replicate_length (K) lm]
          exact Nat.le_mul_of_pos_right K hpos
        -- each expanded term is nilpotent modulo J
        have hterm_nil (L j : Index) (c : I) (m : Index →₀ ℕ) :
            IsNilpotent (f (sc c * (cf L j m * mn m))) := by
          classical
          by_cases hm0 : m = 0
          · subst m
            have hcf0 : cf L j 0 = C [L, j] := by
              dsimp only [cf]
              rw [descendantBulkCoefficient_at_zero]
              simp
            have hmn0 : mn 0 = 1 := by
              dsimp only [mn]
              simp
            rw [hmn0, mul_one, hcf0, map_mul]
            have hC_small : IsTopologicallyNilpotent (C [L, j]) := data.small [L, j] (by simp)
            have hC_nil : IsNilpotent (f (C [L, j])) := hsmall_nil _ hC_small
            have hcommR : sc c * C [L, j] = C [L, j] * sc c :=
              even_weight_central (hsc_mem c) (C [L, j])
            have hcommB : Commute (f (sc c)) (f (C [L, j])) := by
              show f (sc c) * f (C [L, j]) = f (C [L, j]) * f (sc c)
              rw [← map_mul, ← map_mul, hcommR]
            exact hcommB.isNilpotent_mul_left hC_nil
          · have hmono_nil := hmn_nil m hm0
            have hcf_mem := hcf_wt L j m
            have hscf_mem : sc c * cf L j m ∈ grading (6 - 2 * (N : ℤ) -
                (m.sum (fun i n0 => (n0 : ℤ) * wt i) + ([L, j].map wt).sum), 0) := by
              have h := SetLike.GradedMul.mul_mem (hsc_mem c) hcf_mem
              simpa only [Prod.mk_add_mk, zero_add, add_zero] using h
            have hcommR : (sc c * cf L j m) * mn m = mn m * (sc c * cf L j m) :=
              even_weight_central hscf_mem (mn m)
            have hcommB : Commute (f (sc c * cf L j m)) (f (mn m)) := by
              show f (sc c * cf L j m) * f (mn m) = f (mn m) * f (sc c * cf L j m)
              rw [← map_mul, ← map_mul, hcommR]
            rw [← mul_assoc, map_mul]
            exact hcommB.isNilpotent_mul_left hmono_nil
        -- parity and central elements
        have hterm_even (L : Index) (hparL : signDegree L.2 - signDegree a = 0)
            (c : I) (m : Index →₀ ℕ) :
            ∃ n0 : ℤ, sc c * (cf L (toLex (0, c)) m * mn m) ∈ grading (n0, 0) := by
          classical
          by_cases hsc0 : sc c = 0
          · refine ⟨0, ?_⟩
            rw [hsc0, zero_mul]
            exact zero_mem _
          · by_cases hcf0 : cf L (toLex (0, c)) m = 0
            · refine ⟨0, ?_⟩
              rw [hcf0, zero_mul, mul_zero]
              exact zero_mem _
            · have hcfN : descendantBulkCoefficient odd m
                  (fun w => C (w ++ [L, (toLex (0, c))])) ≠ 0 := hcf0
              have hdual : dual (Pi.single c 1) a ≠ 0 := by
                intro hd
                apply hsc0
                dsimp only [sc]
                rw [hd]
                simp
              have hdeg := data.dual_degree c a hdual
              obtain ⟨w, hw, hnw⟩ :=
                exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero odd m
                  (fun w => C (w ++ [L, (toLex (0, c))])) hcfN
              have hperm := (Multiset.coe_eq_coe.mpr (List.mem_permutations.mp
                (List.mem_toFinset.mp hw))).trans (Multiset.coe_toList _)
              have he : Even ((w ++ [L, (toLex (0, c))]).map (letterDeg deg)).sum :=
                not_not.mp fun hodd => hnw (data.rel.even _ (Int.not_even_iff_odd.mp hodd))
              rw [List.map_append, List.sum_append,
                sum_map_of_toMultiset_eq_int w m (letterDeg deg) hperm] at he
              have hp0 := ZMod.intCast_eq_zero_iff_even.mpr he
              rw [Int.cast_add] at hp0
              have hletter_c : letterDeg deg (toLex (0, c)) = (deg c : ℤ) := by
                exact letterDeg_toLex deg 0 c
              have hL_eq : signDegree L.2 = signDegree a := hz2_eq_of_sub _ _ hparL
              have hsign_c : signDegree c = signDegree a := by
                have hsum0 : (deg c : ZMod 2) + signDegree a = 0 := by
                  have h := congrArg (fun k : ℕ => (k : ZMod 2)) hdeg
                  rw [Nat.cast_add] at h
                  have h2 : ((2 * N : ℕ) : ZMod 2) = 0 := by
                    rw [Nat.cast_mul]
                    have htwo : (2 : ZMod 2) = 0 := by decide
                    simp [htwo]
                  simpa [h2, signDegree] using h
                have h1 : signDegree c + signDegree a = 0 := by
                  simpa [signDegree] using hsum0
                exact hz2_zero_add _ _ h1
              have hsuf_par :
                  (((([L, (toLex (0, c))].map (letterDeg deg)).sum : ℤ)) : ZMod 2) = 0 := by
                calc
                  ((([L, (toLex (0, c))].map (letterDeg deg)).sum : ℤ) : ZMod 2)
                      = ((letterDeg deg L : ℤ) : ZMod 2) +
                          ((letterDeg deg (toLex (0, c)) : ℤ) : ZMod 2) := by
                        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                          add_zero, Int.cast_add]
                  _ = signDegree L.2 + signDegree c := by
                        rw [hs_par L, hletter_c]
                        simp only [signDegree, Int.cast_natCast]
                  _ = signDegree a + signDegree a := by rw [hL_eq, hsign_c]
                  _ = 0 := hz2_add_self _
              have hpar_m :
                  (((m.sum (fun i n0 => (n0 : ℤ) * letterDeg deg i) : ℤ)) : ZMod 2) = 0 := by
                rw [hsuf_par, add_zero] at hp0
                exact hp0
              have htIdx_wt' (i : Index) :
                  tIdx i ∈ grading (wt i, (letterDeg deg i : ℤ)) := htIdx_wt i
              have hmn_mem : mn m ∈
                  grading (m.sum (fun i n0 => (n0 : ℤ) * wt i), 0) := by
                have h := graded_monomial_weight wt (fun i => (letterDeg deg i : ℤ))
                  tIdx htIdx_wt' m
                rw [hpar_m] at h
                exact h
              have hcf_mem := hcf_wt L (toLex (0, c)) m
              have hscf_mem : sc c * cf L (toLex (0, c)) m ∈ grading
                  ((6 - 2 * (N : ℤ) -
                    (m.sum (fun i n0 => (n0 : ℤ) * wt i) +
                      ([L, toLex (0, c)].map wt).sum)), 0) := by
                simpa only [Prod.mk_add_mk, zero_add, add_zero] using
                  SetLike.GradedMul.mul_mem (hsc_mem c) hcf_mem
              have hprod_mem := SetLike.GradedMul.mul_mem hscf_mem hmn_mem
              refine ⟨(6 - 2 * (N : ℤ) -
                    (m.sum (fun i n0 => (n0 : ℤ) * wt i) +
                      ([L, toLex (0, c)].map wt).sum)) +
                    (m.sum (fun i n0 => (n0 : ℤ) * wt i)), ?_⟩
              rw [← mul_assoc]
              simpa only [Prod.mk_add_mk, zero_add, add_zero] using hprod_mem
        -- nilpotence of a second residue column modulo J
        have hsecond_even_nil (L : Index)
            (hparL : signDegree L.2 - signDegree a = 0) :
            IsNilpotent (f (second t L (-1) a)) := by
          have hsecond_eq : f (second t L (-1) a) =
              ∑ c : I, ∑ m ∈ sM, f (sc c * (cf L (toLex (0, c)) m * mn m)) := by
            dsimp only [second, residue]
            rw [if_pos (by norm_num : (-1 : ℤ) < 0), map_sum]
            simp only [neg_neg, sub_self, Int.toNat_zero]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [map_mul]
            change f (sc c) * f (eval (D L (D (toLex (0, c)) F)) t) =
              ∑ m ∈ sM, f (sc c * (cf L (toLex (0, c)) m * mn m))
            rw [hmod_eval L (toLex (0, c)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← map_mul]
          have hsecond_eq' : f (second t L (-1) a) =
              ∑ p ∈ (Finset.univ : Finset I).product sM,
                f (sc p.1 * (cf L (toLex (0, p.1)) p.2 * mn p.2)) := by
            rw [hsecond_eq]
            exact (Finset.sum_product (Finset.univ : Finset I) sM
              (fun p : I × (Index →₀ ℕ) =>
                f (sc p.1 * (cf L (toLex (0, p.1)) p.2 * mn p.2)))).symm
          rw [hsecond_eq']
          refine Commute.isNilpotent_sum (s := (Finset.univ : Finset I).product sM)
            (f := fun p : I × (Index →₀ ℕ) =>
              f (sc p.1 * (cf L (toLex (0, p.1)) p.2 * mn p.2))) ?_ ?_
          · intro p hp
            exact hterm_nil L (toLex (0, p.1)) p.1 p.2
          · intro p q hp hq
            obtain ⟨n1, hn1⟩ := hterm_even L hparL p.1 p.2
            obtain ⟨n2, hn2⟩ := hterm_even L hparL q.1 q.2
            have hcommR :
                (sc p.1 * (cf L (toLex (0, p.1)) p.2 * mn p.2)) *
                  (sc q.1 * (cf L (toLex (0, q.1)) q.2 * mn q.2)) =
                (sc q.1 * (cf L (toLex (0, q.1)) q.2 * mn q.2)) *
                  (sc p.1 * (cf L (toLex (0, p.1)) p.2 * mn p.2)) :=
              even_weight_central hn1 (sc q.1 * (cf L (toLex (0, q.1)) q.2 * mn q.2))
            show f (sc p.1 * (cf L (toLex (0, p.1)) p.2 * mn p.2)) *
                f (sc q.1 * (cf L (toLex (0, q.1)) q.2 * mn q.2)) =
                f (sc q.1 * (cf L (toLex (0, q.1)) q.2 * mn q.2)) *
                f (sc p.1 * (cf L (toLex (0, p.1)) p.2 * mn p.2))
            rw [← map_mul, ← map_mul, hcommR]
        have hsecond_P (L : Index) :
            f (second t L (-1) a) ∈
              P0 ((letterDeg deg L - (deg a : ℤ) : ℤ) : ZMod 2) := by
          have hwt := (hs L).2 (-1) a
          change second t L (-1) a ∈ grading
            ((deg L.2 : ℤ) + 2 * (L.1 : ℤ) - (deg a : ℤ) - 2 * (-1),
              signDegree L.2 - signDegree a) at hwt
          have hcast : ((letterDeg deg L - (deg a : ℤ) : ℤ) : ZMod 2) =
              signDegree L.2 - signDegree a := by
            rw [Int.cast_sub]
            change (letterDeg deg L : ZMod 2) - ((deg a : ℤ) : ZMod 2) =
              signDegree L.2 - signDegree a
            rw [hs_par L]
            change signDegree L.2 - ((deg a : ℤ) : ZMod 2) =
              signDegree L.2 - signDegree a
            simp only [signDegree, Int.cast_natCast]
          rw [← hcast] at hwt
          exact hmemP hwt
        have hsecond_nil (L : Index) :
            IsNilpotent (f (second t L (-1) a)) := by
          by_cases hpar : signDegree L.2 - signDegree a = 0
          · exact hsecond_even_nil L hpar
          · have hpar1 : signDegree L.2 - signDegree a = 1 := by
              rcases hz2_cases (signDegree L.2 - signDegree a) with h | h
              · exact absurd h hpar
              · exact h
            have hmem1 : second t L (-1) a ∈ grading
                ((deg L.2 : ℤ) + 2 * (L.1 : ℤ) - (deg a : ℤ) - 2 * (-1), 1) := by
              have h := (hs L).2 (-1) a
              change second t L (-1) a ∈ grading
                ((deg L.2 : ℤ) + 2 * (L.1 : ℤ) - (deg a : ℤ) - 2 * (-1),
                  signDegree L.2 - signDegree a) at h
              rwa [hpar1] at h
            have hsq := hadm.2.2.2
              ((deg L.2 : ℤ) + 2 * (L.1 : ℤ) - (deg a : ℤ) - 2 * (-1))
              (second t L (-1) a) hmem1
            refine ⟨2, ?_⟩
            rw [pow_two, ← map_mul, hsq, map_zero]
        have hnil_mul_P (x y : B) (ex ey : ℤ) (hxP : x ∈ P0 ex) (hyP : y ∈ P0 ey)
            (hx : IsNilpotent x) (hy : IsNilpotent y) : IsNilpotent (x * y) := by
          classical
          let e : Bool → ℤ := fun t => if t then ey else ex
          let v : Bool → B := fun t => if t then y else x
          have hv : ∀ t : Bool, v t ∈ P0 (e t) := by
            intro t
            cases t with
            | false => simpa [e, v] using hxP
            | true => simpa [e, v] using hyP
          have hn : ∀ t : Bool, IsNilpotent (v t) := by
            intro t
            cases t with
            | false => simpa [e, v] using hx
            | true => simpa [e, v] using hy
          obtain ⟨K', hK'⟩ := long_product_zero hP0 e v hv hn Finset.univ
          refine ⟨K' + 1, ?_⟩
          let l : List Bool := [false, true]
          have hlen : K' ≤ ((List.replicate (K' + 1) l).flatten).length := by
            rw [flatten_replicate_length (K' + 1) l]
            dsimp only [l]
            simp
            omega
          have hzero := hK' ((List.replicate (K' + 1) l).flatten)
            (fun t _ => Finset.mem_univ t) hlen
          have hpow := list_prod_pow_eq (α := Bool) (A := B) (K' + 1) l v
          have hlprod : (l.map v).prod = x * y := by
            simp [l, v]
          rw [hlprod] at hpow
          rw [hpow]
          exact hzero
        have hnil_b (l : Index) : IsNilpotent (f (b l)) := by
          by_cases hc : 0 ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 < (l.1 : ℤ)
          · let L : Index := toLex (l.1 - ((n : ℤ) + 1).toNat - 1, l.2)
            have hcol : invCol t l (n + 1) a = - second t L (-1) a := by
              dsimp only [invCol]
              rw [if_pos hc]
            have hb_eq : b l = -(tIdx l * second t L (-1) a) := by
              dsimp only [b]
              rw [hcol, mul_neg]
            rw [hb_eq, map_neg]
            refine IsNilpotent.neg ?_
            rw [map_mul]
            exact hnil_mul_P (f (tIdx l)) (f (second t L (-1) a)) _ _
              (htIdx_P0 l) (hsecond_P L)
              (hsmall_nil (tIdx l) (htIdx_small l)) (hsecond_nil L)
          · have hcol0 : invCol t l (n + 1) a = 0 := by
              dsimp only [invCol]
              rw [if_neg hc]
            have hb0 : b l = 0 := by
              dsimp only [b]
              rw [hcol0, mul_zero]
            rw [hb0, map_zero]
            exact IsNilpotent.zero
        -- finite reduction of the inverse correction modulo J
        let sJ : Finset Index :=
          (htIdx_fin (J : Set R) (ho.mem_nhds J.zero_mem)).toFinset
        have hsum_mod : f (∑' l : Index, invTerm t (z unit + t) (n + 1) a l) =
            ∑ l ∈ sJ, f (b l) := by
          refine hasSum_mod_open hsum_b J ho sJ ?_
          intro l hl
          have hJt : tIdx l ∈ J := by
            by_contra hnot
            exact hl ((htIdx_fin (J : Set R) (ho.mem_nhds J.zero_mem)).mem_toFinset.mpr hnot)
          dsimp only [b]
          exact Ideal.mul_mem_right (invCol t l (n + 1) a) J hJt
        have hfx_eq : f (w n a - unit n a) =
            f (t (n + 1) a) + ∑ l ∈ sJ, f (b l) := by
          rw [hx_eq, map_add, hsum_mod]
        have hb_even (l : Index) : b l ∈ grading (W.1, 0) := by
          have h := hb_wt l
          have hW_eq : W = (W.1, 0) := Prod.ext rfl hW_even
          rwa [hW_eq] at h
        have ht_even : t (n + 1) a ∈ grading (W.1, 0) := by
          have hW_eq : W = (W.1, 0) := Prod.ext rfl hW_even
          rwa [hW_eq] at ht_mem
        have hcomm_b (l1 l2 : Index) : Commute (f (b l1)) (f (b l2)) := by
          have hR : b l1 * b l2 = b l2 * b l1 := even_weight_central (hb_even l1) (b l2)
          show f (b l1) * f (b l2) = f (b l2) * f (b l1)
          rw [← map_mul, ← map_mul, hR]
        have hcomm_tb (l : Index) : Commute (f (t (n + 1) a)) (f (b l)) := by
          have hR : t (n + 1) a * b l = b l * t (n + 1) a :=
            even_weight_central ht_even (b l)
          show f (t (n + 1) a) * f (b l) = f (b l) * f (t (n + 1) a)
          rw [← map_mul, ← map_mul, hR]
        have hA_nil : IsNilpotent (f (t (n + 1) a)) :=
          hsmall_nil (t (n + 1) a) (ht_small (n + 1) a)
        have hsumS_nil : IsNilpotent (∑ l ∈ sJ, f (b l)) := by
          refine Commute.isNilpotent_sum (s := sJ) (f := fun l => f (b l)) ?_ ?_
          · intro l hl
            exact hnil_b l
          · intro l1 l2 hl1 hl2
            exact hcomm_b l1 l2
        have hA_comm_sum : Commute (f (t (n + 1) a)) (∑ l ∈ sJ, f (b l)) :=
          Commute.sum_right sJ (fun l => f (b l)) (f (t (n + 1) a)) (fun l _ => hcomm_tb l)
        have hnil_fx : IsNilpotent (f (w n a - unit n a)) := by
          rw [hfx_eq]
          exact Commute.isNilpotent_add hA_comm_sum hA_nil hsumS_nil
        obtain ⟨N0, hN0⟩ := hnil_fx
        refine ⟨N0, ?_⟩
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change f ((w n a - unit n a) ^ N0) = 0
        rw [map_pow]
        exact hN0
  refine ⟨⟨hw_comp, hw_pos⟩, hw_wt, hw_small⟩

end HodgeAtoms.FormalRuling
