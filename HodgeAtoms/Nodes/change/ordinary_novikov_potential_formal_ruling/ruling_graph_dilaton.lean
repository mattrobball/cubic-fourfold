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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_displacement
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.quotient_suffix
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.graph_dilaton
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- At a displacement the graph point is the tangent evaluated on the dilaton shift plus that displacement. -/
theorem ruling_graph_dilaton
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
        exact (∀ t ∈ displacements, graph t = tangent t (z unit + t))) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second hessTerm tangent
    solutionTerm M
  classical
  intro t ht
  letI : GradedRing grading := SupercommutativeRing.graded (A := R)
  have hbasis := hadm.1
  have hsc := hadm.2.2.1
  obtain ⟨_, hd, hdd, _, _, _⟩ := ruling_residue_bounds data hadm t ht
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
  have ht_hom (j : Index) :
      ∃ m : ℤ, t j.1 j.2 ∈ grading (m, letterDeg deg j) := by
    refine ⟨2 - (deg j.2 : ℤ) - 2 * (j.1 : ℤ), ?_⟩
    have hw := ht.2.1 j.1 j.2
    have hpar : (0 : ZMod 2) - signDegree j.2 = (letterDeg deg j : ZMod 2) := by
      rw [zero_sub, ZMod.neg_eq_self_mod_two, hsd]
    simpa only [hpar] using hw
  have ht_fin (U : Set R) (hU : U ∈ nhds (0 : R)) :
      {j : Index | t j.1 j.2 ∉ U}.Finite := by
    let g : Index → ℤ × I := fun j => (((j.1 : ℕ) : ℤ), j.2)
    have hg : Function.Injective g := by
      intro x y hxy
      have h1 : x.1 = y.1 := by
        have hz : ((x.1 : ℕ) : ℤ) = ((y.1 : ℕ) : ℤ) := by
          simpa only [g] using congrArg Prod.fst hxy
        exact_mod_cast hz
      have h2 : x.2 = y.2 := by
        simpa only [g] using congrArg Prod.snd hxy
      exact Prod.ext h1 h2
    have hfin := (ht.1.1.1 U hU).preimage hg.injOn
    simpa [g, Set.preimage] using hfin
  funext n b
  have hmain : gradient t n b = ∑' l : Index, hessTerm t (z unit + t) n b l := by
    by_cases hn : 0 ≤ n
    · have hgrad0 : gradient t n b = 0 := by
        dsimp only [gradient, residue]
        rw [if_neg (not_lt.mpr hn)]
      have hhess0 : ∀ l : Index, hessTerm t (z unit + t) n b l = 0 := by
        intro l
        dsimp only [hessTerm, second, residue]
        rw [if_neg (not_lt.mpr hn), mul_zero]
      rw [hgrad0]
      have hfun : (fun l : Index => hessTerm t (z unit + t) n b l) = fun _ => 0 :=
        funext hhess0
      rw [hfun, tsum_zero]
    · have hnlt : n < 0 := not_le.mp hn
      refine eq_of_open_quotients (fun J => J.IsHomogeneous grading) hbasis
        (gradient t n b) (∑' l : Index, hessTerm t (z unit + t) n b l) ?_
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
      obtain ⟨PQ, s, K, hPQ, htQ⟩ := finitePoint_reduction deg
        (fun j : Index => t j.1 j.2) ht_hom (fun j => ht.2.2 j.1 j.2) ht_fin J hJ_open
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
      let tQ : Index → R ⧸ J := fun x => f (t x.1 x.2)
      let wt : Index → ℤ := fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)
      have heval1 (j : Index) :
          f (eval (D j F) t) = wordEval deg CQ s K tQ [j] := by
        have hfun : (fun μ : Index →₀ ℕ =>
            descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
              (fun w => C (w ++ [j])) * ((μ.support.sort (· ≤ ·)).map fun x => t x.1 x.2 ^ μ x).prod) =
            term (D j F) t := by
          funext μ
          simp only [term]
          rw [hDF j]
        have hx : HasSum (fun μ : Index →₀ ℕ =>
            descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
              (fun w => C (w ++ [j])) * ((μ.support.sort (· ≤ ·)).map fun x => t x.1 x.2 ^ μ x).prod)
            (eval (D j F) t) := by
          rw [hfun]
          simpa only [eval, term, D, F, valid, signDegree] using (hd j).hasSum
        exact bulk_suffix_mod_open hsc deg wt (6 - 2 * (N : ℤ)) C data.weight data.rel.symm
          (fun x => t x.1 x.2) [j] hx J hJ_open hPQ htQ
      have heval2 (l j : Index) :
          f (eval (D l (D j F)) t) = wordEval deg CQ s K tQ [l, j] := by
        have hfun : (fun μ : Index →₀ ℕ =>
            descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
              (fun w => C (w ++ [l, j])) * ((μ.support.sort (· ≤ ·)).map fun x => t x.1 x.2 ^ μ x).prod) =
            term (D l (D j F)) t := by
          funext μ
          simp only [term]
          rw [hDDF j l]
        have hx : HasSum (fun μ : Index →₀ ℕ =>
            descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
              (fun w => C (w ++ [l, j])) * ((μ.support.sort (· ≤ ·)).map fun x => t x.1 x.2 ^ μ x).prod)
            (eval (D l (D j F)) t) := by
          rw [hfun]
          simpa only [eval, term, D, F, valid, signDegree] using (hdd j l).hasSum
        exact bulk_suffix_mod_open hsc deg wt (6 - 2 * (N : ℤ)) C data.weight data.rel.symm
          (fun x => t x.1 x.2) [l, j] hx J hJ_open hPQ htQ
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
      have hsecondQ (l : Index) (b : I) :
          f (second t l n b) = TLetter deg DQ CQ s K tQ (ofLex l).1 (ofLex l).2 n b := by
        have hl : toLex ((ofLex l).1, (ofLex l).2) = l := by
          rw [Prod.mk.eta]
          exact toLex_ofLex l
        rw [← hl, TLetter_apply_neg _ _ n hnlt b]
        dsimp only [second, residue]
        rw [if_pos hnlt, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc,
          heval2 (toLex ((ofLex l).1, (ofLex l).2)) (((-n - 1).toNat), c), hsign]
        rfl
      have hgradQ : f (gradient t n b) =
          ∑ c : I, DQ c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
            wordEval deg CQ s K tQ [toLex (((-n - 1).toNat), c)]) := by
        dsimp only [gradient, residue]
        rw [if_pos hnlt, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc,
          heval1 ((((-n - 1).toNat)), c), hsign]
        rfl
      let a : Index := toLex (1, one)
      have hz0 : ∀ l : Index, l ≠ a → z unit l.1 l.2 = 0 := by
        intro l hl
        dsimp only [z, unit]
        split_ifs with hc
        · exfalso
          apply hl
          have h1 : l.1 = 1 := by
            have hz1 : ((l.1 : ℕ) : ℤ) - 1 = 0 := hc.1
            have hz1' : ((l.1 : ℕ) : ℤ) = 1 := by omega
            exact_mod_cast hz1'
          have hpair : ofLex l = (1, one) := Prod.ext h1 hc.2
          exact (toLex_ofLex l).symm.trans (by simpa only [a] using congrArg toLex hpair)
        · rfl
      have hzterm : ∀ l : Index, l ≠ a → hessTerm t (z unit) n b l = 0 := by
        intro l hl
        dsimp only [hessTerm]
        rw [hz0 l hl, zero_mul]
      have hza : z unit a.1 a.2 = 1 := by
        dsimp only [z, unit]
        change (if ((1 : ℕ) : ℤ) - 1 = 0 ∧ one = one then (1 : R) else 0) = 1
        norm_num
      have hsum_t : Summable (fun l : Index => hessTerm t t n b l) :=
        ((ruling_displacement data hadm t ht).2.2.2.2.2 t ht.1).1 n b
      have hsum_z : Summable (fun l : Index => hessTerm t (z unit) n b l) := by
        have hhs : HasSum (fun l : Index => hessTerm t (z unit) n b l)
            (∑ l ∈ ({a} : Finset Index), hessTerm t (z unit) n b l) :=
          hasSum_sum_of_ne_finset_zero (s := {a}) (fun l hl => hzterm l (by simpa using hl))
        rw [Finset.sum_singleton] at hhs
        exact hhs.summable
      have hterm_add (l : Index) :
          hessTerm t (z unit + t) n b l =
            hessTerm t (z unit) n b l + hessTerm t t n b l := by
        change (z unit l.1 l.2 + t l.1 l.2) * second t l n b =
          z unit l.1 l.2 * second t l n b + t l.1 l.2 * second t l n b
        rw [add_mul]
      have htsum_split :
          (∑' l : Index, hessTerm t (z unit + t) n b l) =
            second t a n b + ∑' l : Index, hessTerm t t n b l := by
        calc (∑' l : Index, hessTerm t (z unit + t) n b l)
            = ∑' l : Index, (hessTerm t (z unit) n b l + hessTerm t t n b l) := by
                rw [show (fun l : Index => hessTerm t (z unit + t) n b l) =
                    (fun l : Index => hessTerm t (z unit) n b l + hessTerm t t n b l) from
                    funext hterm_add]
          _ = (∑' l : Index, hessTerm t (z unit) n b l) +
                ∑' l : Index, hessTerm t t n b l :=
                Summable.tsum_add hsum_z hsum_t
          _ = second t a n b + ∑' l : Index, hessTerm t t n b l := by
                rw [tsum_eq_single a (fun l hl => hzterm l hl)]
                congr 1
                dsimp only [hessTerm]
                rw [hza, one_mul]
      have htsupp : ∀ l : Index, l ∉ s → hessTerm t t n b l ∈ J := by
        intro l hl
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change f (hessTerm t t n b l) = 0
        dsimp only [hessTerm]
        rw [map_mul]
        have htl : f (t l.1 l.2) = 0 := by
          change tQ l = 0
          exact htQ.supp l hl
        rw [htl, zero_mul]
      have hsum_open : f (∑' l : Index, hessTerm t t n b l) =
          ∑ l ∈ s, f (hessTerm t t n b l) := by
        simpa only [f] using hasSum_mod_open hsum_t.hasSum J hJ_open s htsupp
      have hterm_t (l : Index) :
          f (hessTerm t t n b l) =
            tQ l * TLetter deg DQ CQ s K tQ (ofLex l).1 (ofLex l).2 n b := by
        dsimp only [hessTerm]
        rw [map_mul]
        have hfl : f (t l.1 l.2) = tQ l := rfl
        rw [hfl, hsecondQ l b]
      have ht_sum_eq :
          f (∑' l : Index, hessTerm t t n b l) =
            ∑ l ∈ s, tQ l * TLetter deg DQ CQ s K tQ (ofLex l).1 (ofLex l).2 n b := by
        rw [hsum_open]
        exact Finset.sum_congr rfl fun l _ => hterm_t l
      have hseconda : f (second t a n b) = TLetter deg DQ CQ s K tQ 1 one n b := by
        have h := hsecondQ a b
        have h1 : (ofLex a).1 = (1 : ℕ) := by simp only [a, ofLex_toLex]
        have h2 : (ofLex a).2 = one := by simp only [a, ofLex_toLex]
        rw [h1, h2] at h
        exact h
      calc f (gradient t n b)
          = ∑ c : I, DQ c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
              wordEval deg CQ s K tQ [toLex (((-n - 1).toNat), c)]) := hgradQ
        _ = TLetter deg DQ CQ s K tQ 1 one n b +
              ∑ x ∈ s, tQ x * TLetter deg DQ CQ s K tQ (ofLex x).1 (ofLex x).2 n b := by
              simpa only [DQ, CQ, tQ] using
                finiteLoop_graph_dilaton hPQ hrelQ htQ n hnlt b
        _ = f (second t a n b) + f (∑' l : Index, hessTerm t t n b l) := by
              rw [hseconda, ht_sum_eq]
        _ = f (second t a n b + ∑' l : Index, hessTerm t t n b l) := by
              rw [map_add]
        _ = f (∑' l : Index, hessTerm t (z unit + t) n b l) := by
              rw [htsum_split]
  dsimp only [graph, tangent]
  change (z unit + t) n b + gradient t n b =
    (z unit + t) n b + ∑' l : Index, hessTerm t (z unit + t) n b l
  rw [hmain]

end HodgeAtoms.FormalRuling
