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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_residue_bounds
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.quotient_suffix
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.graph_dilaton
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.operators.api
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- For each primary, the shifted solution applied to the unit equals the graph, and the solution image of the completed positive inputs is stable under the shift. -/
theorem ruling_primary_shift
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
        let residue (f : Index → R) : Loop := fun n b =>
          if n < 0 then
            let k := (-n - 1).toNat
            ∑ a, algebraMap ℂ R (dual (Pi.single a 1) b) *
              (-1 : R) ^ (k + (signDegree a).val) * f (k, a)
          else 0
        let gradient (t : Loop) : Loop := residue fun j => eval (D j F) t
        let graph (t : Loop) : Loop := z unit + t + gradient t
        let second (t : Loop) (l : Index) : Loop := residue fun j => eval (D l (D j F)) t
        let solutionTerm (τ v : Loop) (n : ℤ) (a : I) (l : Index) : R :=
          v l.1 l.2 * second τ (0, l.2) (n - l.1) a
        let M (τ v : Loop) : Loop :=
          v + fun n a => ∑' l, solutionTerm τ v n a l
        exact (∀ τ ∈ primaries,
            z (M τ unit) = graph τ ∧
            ∀ v ∈ P, ∃ w ∈ P, z (M τ v) = M τ w)) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries residue gradient graph second solutionTerm M
  classical
  intro τ hτ
  letI : GradedRing grading := SupercommutativeRing.graded (A := R)
  have hbasis := hadm.1
  have hsc := hadm.2.2.1
  obtain ⟨_, hd, hdd, _, _, _⟩ := ruling_residue_bounds data hadm τ hτ.1
  have hletter (j : Index) : letterDeg deg j = (deg (ofLex j).2 : ℤ) := by
    have hη : toLex ((ofLex j).1, (ofLex j).2) = j := by
      rw [Prod.mk.eta]
      exact toLex_ofLex j
    have h := letterDeg_toLex deg (ofLex j).1 (ofLex j).2
    rw [hη] at h
    exact h
  have hodd : (fun j : Index => decide (deg (ofLex j).2 % 2 = 1)) =
      (fun j : Index => decide (Odd (letterDeg deg j))) := by
    funext j
    rw [hletter j]
    by_cases h : deg (ofLex j).2 % 2 = 1
    · have hO : Odd ((deg (ofLex j).2 : ℕ) : ℤ) := by
        rw [Int.odd_natCast, Nat.odd_iff]
        exact h
      simp [h, hO]
    · have hO : ¬ Odd ((deg (ofLex j).2 : ℕ) : ℤ) := by
        rw [Int.odd_natCast, Nat.odd_iff]
        exact h
      simp [h, hO]
  have hsd : ∀ x : Index, (letterDeg deg x : ZMod 2) = signDegree x.2 := by
    intro x
    rw [hletter x]
    simp only [signDegree]
    exact Int.cast_natCast _
  have hDF (j : Index) (m : Index →₀ ℕ) :
      D j F m = descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) m
        (fun w => C (w ++ [j])) := by
    have h := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [] j m
    dsimp only at h
    have hF : ∀ μ : Index →₀ ℕ,
        F μ = descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
          (fun w => C (w ++ [])) := by
      intro μ
      simp only [F, hodd, List.append_nil]
      have hη : C = (fun w : List Index => C w) := by
        funext w
        rfl
      rw [hη]
    simpa only [D, valid, hF, hsd] using h
  have hDDF (j l : Index) (m : Index →₀ ℕ) :
      D l (D j F) m = descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) m
        (fun w => C (w ++ [l, j])) := by
    have h := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [j] l m
    dsimp only at h
    simpa only [D, valid, hDF j, hsd] using h
  have hMunit (n : ℤ) (b : I) :
      M τ unit n b = unit n b + second τ (toLex (0, one)) n b := by
    change unit n b + ∑' l : Index, solutionTerm τ unit n b l = _
    congr 1
    rw [tsum_eq_single (toLex (0, one))]
    · simp only [solutionTerm, unit, ofLex_toLex]
      change (if ((0 : ℕ) : ℤ) = 0 ∧ one = one then (1 : R) else 0) *
        second τ (toLex (0, one)) (n - (0 : ℕ)) b = second τ (toLex (0, one)) n b
      simp
    · intro l hl
      have hu : unit l.1 l.2 = 0 := by
        dsimp only [unit]
        split_ifs with h
        · exfalso
          apply hl
          have h1 : (ofLex l).1 = 0 := by exact_mod_cast h.1
          have h2 : (ofLex l).2 = one := h.2
          exact (toLex_ofLex l).symm.trans (congrArg toLex (Prod.ext h1 h2))
        · rfl
      simp only [solutionTerm, hu, zero_mul]
  constructor
  · funext n b
    refine eq_of_open_quotients (fun J => J.IsHomogeneous grading) hbasis
      (z (M τ unit) n b) (graph τ n b) ?_
    intro J hJ hJ_hom hJ_open
    let f := Ideal.Quotient.mk J
    letI : Algebra ℂ (R ⧸ J) := (f.comp (algebraMap ℂ R)).toAlgebra' fun c x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change f (algebraMap ℂ R c) * f r = f r * f (algebraMap ℂ R c)
      rw [← map_mul, ← map_mul, Algebra.commutes]
    letI : Module ℚ (R ⧸ J) :=
      (((f.comp (algebraMap ℂ R)).comp (algebraMap ℚ ℂ)).toAlgebra' fun q x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (algebraMap ℂ R (algebraMap ℚ ℂ q)) * f r =
          f r * f (algebraMap ℂ R (algebraMap ℚ ℂ q))
        rw [← map_mul, ← map_mul, Algebra.commutes]).toModule
    have hτ_hom (j : Index) :
        ∃ m : ℤ, τ j.1 j.2 ∈ grading (m, letterDeg deg j) := by
      refine ⟨2 - (deg j.2 : ℤ) - 2 * (j.1 : ℤ), ?_⟩
      have hw := hτ.1.2.1 j.1 j.2
      have hpar : (0 : ZMod 2) - signDegree j.2 = (letterDeg deg j : ZMod 2) := by
        rw [zero_sub, ZMod.neg_eq_self_mod_two, hsd]
      simpa only [hpar] using hw
    have hτ_fin (U : Set R) (hU : U ∈ nhds (0 : R)) :
        {j : Index | τ j.1 j.2 ∉ U}.Finite := by
      let f : Index → ℤ × I := fun j => (((j.1 : ℕ) : ℤ), j.2)
      have hf : Function.Injective f := by
        intro x y hxy
        have h1 : x.1 = y.1 := by
          have hz : ((x.1 : ℕ) : ℤ) = ((y.1 : ℕ) : ℤ) := by
            simpa only [f] using congrArg Prod.fst hxy
          exact_mod_cast hz
        have h2 : x.2 = y.2 := by
          simpa only [f] using congrArg Prod.snd hxy
        exact Prod.ext h1 h2
      have hfin := (hτ.1.1.1.1 U hU).preimage hf.injOn
      simpa [f, Set.preimage] using hfin
    obtain ⟨PQ, s, K, hPQ, htQ⟩ := finitePoint_reduction deg (fun j : Index => τ j.1 j.2)
      hτ_hom (fun j => hτ.1.2.2 j.1 j.2) hτ_fin J hJ_open
    have hrelQ : WordRelations one deg
        (fun i j => f (algebraMap ℂ R (g i j)))
        (fun i j => f (algebraMap ℂ R (dual (Pi.single i 1) j)))
        (fun w => f (C w)) :=
      data.rel.map f
        (fun w y => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [← map_mul, ← map_mul, even_weight_central (data.weight w) r])
        (fun i j y => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [← map_mul, ← map_mul, Algebra.commutes])
        (fun i j y => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [← map_mul, ← map_mul, Algebra.commutes])
    let DQ : I → I → R ⧸ J := fun a c => f (algebraMap ℂ R (dual (Pi.single a 1) c))
    let CQ : List Index → R ⧸ J := fun w => f (C w)
    let τQ : Index → R ⧸ J := fun x => f (τ x.1 x.2)
    let wt : Index → ℤ := fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)
    have heval1 (j : Index) :
        f (eval (D j F) τ) = wordEval deg CQ s K τQ [j] := by
      have hfun : (fun μ : Index →₀ ℕ =>
          descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
            (fun w => C (w ++ [j])) * ((μ.support.sort (· ≤ ·)).map fun x => τ x.1 x.2 ^ μ x).prod) =
          term (D j F) τ := by
        funext μ
        simp only [term]
        rw [hDF j]
      have hx : HasSum (fun μ : Index →₀ ℕ =>
          descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
            (fun w => C (w ++ [j])) * ((μ.support.sort (· ≤ ·)).map fun x => τ x.1 x.2 ^ μ x).prod)
          (eval (D j F) τ) := by
        rw [hfun]
        simpa only [eval, term, D, F, valid, signDegree] using (hd j).hasSum
      exact bulk_suffix_mod_open hsc deg wt (6 - 2 * (N : ℤ)) C data.weight data.rel.symm
        (fun x => τ x.1 x.2) [j] hx J hJ_open hPQ htQ
    have heval2 (l j : Index) :
        f (eval (D l (D j F)) τ) = wordEval deg CQ s K τQ [l, j] := by
      have hfun : (fun μ : Index →₀ ℕ =>
          descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
            (fun w => C (w ++ [l, j])) * ((μ.support.sort (· ≤ ·)).map fun x => τ x.1 x.2 ^ μ x).prod) =
          term (D l (D j F)) τ := by
        funext μ
        simp only [term]
        rw [hDDF j l]
      have hx : HasSum (fun μ : Index →₀ ℕ =>
          descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
            (fun w => C (w ++ [l, j])) * ((μ.support.sort (· ≤ ·)).map fun x => τ x.1 x.2 ^ μ x).prod)
          (eval (D l (D j F)) τ) := by
        rw [hfun]
        simpa only [eval, term, D, F, valid, signDegree] using (hdd j l).hasSum
      exact bulk_suffix_mod_open hsc deg wt (6 - 2 * (N : ℤ)) C data.weight data.rel.symm
        (fun x => τ x.1 x.2) [l, j] hx J hJ_open hPQ htQ
    have hsign (k : ℕ) (c : I) (x : R ⧸ J) :
        (-1 : R ⧸ J) ^ (k + (signDegree c).val) * x = ((-1 : ℤ) ^ (k + deg c)) • x := by
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      rw [pow_add, pow_add]
      congr 1
      simp only [signDegree, ZMod.val_natCast]
      have hdiv : 2 * (deg c / 2) + deg c % 2 = deg c := Nat.div_add_mod (deg c) 2
      conv_rhs => rw [← hdiv, pow_add, pow_mul]
      simp only [neg_one_sq, one_pow, one_mul]
    have hMunitQ (m : ℤ) (c : I) :
        f (M τ unit m c) = TLetter deg DQ CQ s K τQ 0 one m c := by
      rw [hMunit m c, map_add]
      by_cases hm : 0 ≤ m
      · rw [TLetter_apply_nonneg 0 one m hm c]
        have hsec : second τ (toLex (0, one)) m c = 0 := by
          dsimp only [second, residue]
          rw [if_neg (not_lt.mpr hm)]
        rw [hsec, map_zero, add_zero]
        dsimp only [unit]
        by_cases hm0 : m = 0
        · by_cases hc : c = one <;> simp [hm0, hc]
        · simp [hm0]
      · have hmlt : m < 0 := not_le.mp hm
        rw [TLetter_apply_neg 0 one m hmlt c]
        have hu : unit m c = 0 := by
          dsimp only [unit]
          have hne : m ≠ 0 := ne_of_lt hmlt
          simp [hne]
        rw [hu, map_zero, zero_add]
        dsimp only [second, residue]
        rw [if_pos hmlt, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc,
          heval2 (toLex (0, one)) (((-m - 1).toNat), a), hsign]
        rfl
    have hcoeff (a : I) :
        letterCoeff deg DQ CQ s K τQ 0 one a = τQ (toLex (0, a)) := by
      rw [letterCoeff_eq_lead hrelQ s K τQ 0 one a]
      have hlo := lead_one (hP := hPQ) (hC := hrelQ) (ht := htQ) a
      have hsum0 : (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
          τQ x * lead deg DQ CQ s K τQ (lower x) a) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        split_ifs with hx
        · rfl
        · have hxne : ((ofLex x).1 : ℤ) ≠ 0 := by exact_mod_cast hx
          have hτ0 : τ (ofLex x).1 (ofLex x).2 = 0 := hτ.2 _ hxne _
          simp only [τQ]
          change f (τ (ofLex x).1 (ofLex x).2) * _ = 0
          rw [hτ0, map_zero, zero_mul]
      rw [hsum0, add_zero] at hlo
      exact hlo
    have hcoeff_raw (a : I) :
        letterCoeff deg (fun i j => Ideal.Quotient.mk J (algebraMap ℂ R (dual (Pi.single i 1) j)))
          (fun w => Ideal.Quotient.mk J (C w)) s K
          (fun j => Ideal.Quotient.mk J (τ j.1 j.2)) 0 one a =
          Ideal.Quotient.mk J (τ (toLex ((0 : ℕ), a)).1 (toLex ((0 : ℕ), a)).2) := by
      have h := hcoeff a
      simpa only [DQ, CQ, τQ, f] using h
    have hlhs : f (z (M τ unit) n b) =
        TLetter deg DQ CQ s K τQ 1 one n b +
          ∑ a : I, τQ (toLex (0, a)) * TLetter deg DQ CQ s K τQ 0 a n b := by
      change f (M τ unit (n - 1) b) = _
      rw [hMunitQ (n - 1) b]
      have hls := congrFun (congrFun (loopShift_TLetter hPQ hrelQ htQ 0 one) n) b
      rw [loopShift_apply] at hls
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        f, hcoeff_raw] at hls
      simpa only [DQ, CQ, τQ, f] using hls
    rw [hlhs]
    change _ = f (unit (n - 1) b + τ n b + gradient τ n b)
    rw [map_add, map_add]
    by_cases hn : 0 ≤ n
    · have hgrad : gradient τ n b = 0 := by
        dsimp only [gradient, residue]
        rw [if_neg (not_lt.mpr hn)]
      rw [hgrad, map_zero, add_zero]
      congr 1
      · rw [TLetter_apply_nonneg 1 one n hn b]
        dsimp only [unit]
        change (if n = ((1 : ℕ) : ℤ) then (if b = one then (1 : R ⧸ J) else 0) else 0) =
          f (if n - 1 = 0 ∧ b = one then (1 : R) else 0)
        by_cases hn1 : n = 1
        · subst hn1
          by_cases hb : b = one
          · have hc : (1 : ℤ) - 1 = 0 ∧ b = one := ⟨by norm_num, hb⟩
            rw [if_pos (show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num), if_pos hb, if_pos hc]
            exact (map_one f).symm
          · have hc : ¬ ((1 : ℤ) - 1 = 0 ∧ b = one) := fun h => hb h.2
            rw [if_pos (show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num), if_neg hb, if_neg hc]
            exact (map_zero f).symm
        · have hne : n ≠ ((1 : ℕ) : ℤ) := by exact_mod_cast hn1
          have hc : ¬ (n - 1 = 0 ∧ b = one) := fun h => hn1 (by omega)
          rw [if_neg hne, if_neg hc]
          exact (map_zero f).symm
      · by_cases hn0 : n = 0
        · subst hn0
          rw [Finset.sum_eq_single b]
          · rw [TLetter_apply_nonneg 0 b 0 (le_refl 0) b]
            have hτQ : τQ (toLex ((0 : ℕ), b)) = f (τ 0 b) := rfl
            rw [hτQ]
            simp
          · intro a _ hab
            rw [TLetter_apply_nonneg 0 a 0 (le_refl 0) b]
            rw [if_pos (show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num), if_neg hab.symm, mul_zero]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · have hτ0 : τ n b = 0 := hτ.2 n hn0 b
          rw [hτ0, map_zero]
          apply Finset.sum_eq_zero
          intro a _
          rw [TLetter_apply_nonneg 0 a n hn b]
          have hne : n ≠ ((0 : ℕ) : ℤ) := by exact_mod_cast hn0
          rw [if_neg hne, mul_zero]
    · have hnlt : n < 0 := not_le.mp hn
      have hu0 : unit (n - 1) b = 0 := by
        dsimp only [unit]
        have hne : n - 1 ≠ 0 := by omega
        simp [hne]
      have hτ0 : τ n b = 0 := hτ.2 n (ne_of_lt hnlt) b
      rw [hu0, hτ0, map_zero, add_zero, zero_add]
      have hgradQ : f (gradient τ n b) =
          ∑ c : I, DQ c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
            wordEval deg CQ s K τQ [toLex (((-n - 1).toNat), c)]) := by
        dsimp only [gradient, residue]
        rw [if_pos hnlt, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc,
          heval1 ((((-n - 1).toNat)), c), hsign]
        rfl
      rw [hgradQ, finiteLoop_graph_dilaton hPQ hrelQ htQ n hnlt b]
      congr 1
      let s0 : Finset Index := Finset.univ.image (fun a : I => toLex (0, a))
      have hsub1 : (∑ a : I, τQ (toLex (0, a)) * TLetter deg DQ CQ s K τQ 0 a n b) =
          ∑ x ∈ s ∪ s0, τQ x * TLetter deg DQ CQ s K τQ (ofLex x).1 (ofLex x).2 n b := by
        have himg : (∑ a : I, τQ (toLex (0, a)) * TLetter deg DQ CQ s K τQ 0 a n b) =
            ∑ x ∈ s0, τQ x * TLetter deg DQ CQ s K τQ (ofLex x).1 (ofLex x).2 n b := by
          symm
          rw [Finset.sum_image]
          · rfl
          · intro a _ c _ h
            exact congrArg (fun p : Index => (ofLex p).2) h
        rw [himg]
        refine Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_
        have hx0 : (ofLex x).1 ≠ 0 := by
          intro h0
          apply hx
          refine Finset.mem_image.mpr ⟨(ofLex x).2, Finset.mem_univ _, ?_⟩
          have hpair : ((0 : ℕ), (ofLex x).2) = ofLex x := Prod.ext h0.symm rfl
          exact (congrArg toLex hpair).trans (toLex_ofLex x)
        have hτx : τ (ofLex x).1 (ofLex x).2 = 0 := hτ.2 _ (by exact_mod_cast hx0) _
        simp only [τQ]
        change f (τ (ofLex x).1 (ofLex x).2) * _ = 0
        rw [hτx, map_zero, zero_mul]
      have hsub2 : (∑ x ∈ s, τQ x * TLetter deg DQ CQ s K τQ (ofLex x).1 (ofLex x).2 n b) =
          ∑ x ∈ s ∪ s0, τQ x * TLetter deg DQ CQ s K τQ (ofLex x).1 (ofLex x).2 n b := by
        refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
        simp only [τQ]
        rw [htQ.supp x hx, zero_mul]
      rw [hsub1, ← hsub2]
  · intro v hv
    refine ⟨z v, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro U hU
      let f : ℤ × I → ℤ × I := fun j => (j.1 - 1, j.2)
      have hf : Function.Injective f := by
        intro x y hxy
        have h1 : x.1 - 1 = y.1 - 1 := by
          simpa only [f] using congrArg Prod.fst hxy
        have h2 : x.2 = y.2 := by
          simpa only [f] using congrArg Prod.snd hxy
        exact Prod.ext (by omega) h2
      have hfin := (hv.1.1 U hU).preimage hf.injOn
      simpa [f, z, Set.preimage] using hfin
    · obtain ⟨W, hW⟩ := hv.1.2
      refine ⟨W.image (fun u : ℤ × ZMod 2 => (u.1 + 2, u.2)), fun n a => ?_⟩
      have hmem := hW (n - 1) a
      have hle : (⨆ u ∈ W, grading (u.1 - (deg a : ℤ) - 2 * ((n : ℤ) - 1),
            u.2 - signDegree a)) ≤
          (⨆ u ∈ W.image (fun u : ℤ × ZMod 2 => (u.1 + 2, u.2)),
            grading (u.1 - (deg a : ℤ) - 2 * (n : ℤ), u.2 - signDegree a)) := by
        refine iSup_le fun u => iSup_le fun hu => ?_
        refine le_iSup₂_of_le (u.1 + 2, u.2)
          (Finset.mem_image.mpr ⟨u, hu, rfl⟩) ?_
        have heq : u.1 - (deg a : ℤ) - 2 * ((n : ℤ) - 1) =
            (u.1 + 2) - (deg a : ℤ) - 2 * (n : ℤ) := by omega
        rw [heq]
      change v (n - 1) a ∈ ⨆ u ∈ W.image (fun u : ℤ × ZMod 2 => (u.1 + 2, u.2)),
        grading (u.1 - (deg a : ℤ) - 2 * (n : ℤ), u.2 - signDegree a)
      exact hle hmem
    · funext n a
      dsimp only [pos, z]
      split_ifs with hn
      · have hvneg : v (n - 1) a = 0 := by
          have h := congrFun (congrFun hv.2 (n - 1)) a
          dsimp only [pos] at h
          rw [if_pos (by omega)] at h
          exact h.symm
        exact hvneg.symm
      · rfl
    · funext n a
      change v (n - 1) a + ∑' l : Index, solutionTerm τ v (n - 1) a l =
        v (n - 1) a + ∑' l : Index, solutionTerm τ (z v) n a l
      congr 1
      let shiftIdx : Index → Index := fun l => toLex ((ofLex l).1 + 1, (ofLex l).2)
      have hshift_inj : Function.Injective shiftIdx := by
        intro x y hxy
        have hxy' : ((ofLex x).1 + 1, (ofLex x).2) = ((ofLex y).1 + 1, (ofLex y).2) := by
          have h := congrArg ofLex hxy
          simpa only [shiftIdx, ofLex_toLex] using h
        have h1 : (ofLex x).1 = (ofLex y).1 :=
          Nat.succ.inj (congrArg Prod.fst hxy')
        have h2 : (ofLex x).2 = (ofLex y).2 := by
          simpa using congrArg Prod.snd hxy'
        have hpair : ofLex x = ofLex y := Prod.ext h1 h2
        exact (toLex_ofLex x).symm.trans ((congrArg toLex hpair).trans (toLex_ofLex y))
      have hterm_eq : (fun l : Index => solutionTerm τ v (n - 1) a l) =
          (fun l : Index => solutionTerm τ (z v) n a (shiftIdx l)) := by
        funext l
        have h1 : (((ofLex l).1 + 1 : ℕ) : ℤ) - 1 = ((ofLex l).1 : ℤ) := by omega
        have h2 : n - (((ofLex l).1 + 1 : ℕ) : ℤ) = n - 1 - ((ofLex l).1 : ℤ) := by omega
        change v (ofLex l).1 (ofLex l).2 * second τ (toLex (0, (ofLex l).2)) (n - 1 - (ofLex l).1) a =
          v (((ofLex l).1 + 1 : ℕ) - 1) (ofLex l).2 *
            second τ (toLex (0, (ofLex l).2)) (n - ((ofLex l).1 + 1 : ℕ)) a
        rw [h1, h2]
      rw [hterm_eq]
      refine hshift_inj.tsum_eq ?_
      intro l hl
      rw [Function.mem_support] at hl
      have hl0 : (ofLex l).1 ≠ 0 := by
        intro h0
        apply hl
        have hvneg : v (-1) (ofLex l).2 = 0 := by
          have h := congrFun (congrFun hv.2 (-1)) (ofLex l).2
          dsimp only [pos] at h
          rw [if_pos (by omega)] at h
          exact h.symm
        change v ((ofLex l).1 - 1) (ofLex l).2 * _ = 0
        rw [h0]
        simp [hvneg]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hl0
      refine ⟨toLex (k, (ofLex l).2), ?_⟩
      dsimp only [shiftIdx]
      simp only [ofLex_toLex]
      have hpair : (k + 1, (ofLex l).2) = ofLex l := Prod.ext hk.symm rfl
      exact (congrArg toLex hpair).trans (toLex_ofLex l)

end HodgeAtoms.FormalRuling
