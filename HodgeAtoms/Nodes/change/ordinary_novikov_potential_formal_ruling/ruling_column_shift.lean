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

/-- At every displacement shifting a tangent column of mode k yields the next column plus the primary columns weighted by the residue of the original column. -/
theorem ruling_column_shift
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
        let col (t : Loop) (k : ℕ) (a : I) (n : ℤ) (b : I) :=
          if 0 ≤ n then (if n = (k : ℤ) then (if b = a then (1 : R) else 0) else 0)
          else second t (toLex (k,a)) n b
        exact (∀ τ ∈ displacements, ∀ k a n b,
          col τ k a (n-1) b = col τ (k+1) a n b +
            ∑ c, second τ (toLex (k,a)) (-1) c * col τ 0 c n b)) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries residue gradient graph second col
  classical
  intro τ hτ k a n b
  letI : GradedRing grading := SupercommutativeRing.graded (A := R)
  have hbasis := hadm.1
  have hsc := hadm.2.2.1
  obtain ⟨_, hd, hdd, _, _, _⟩ := ruling_residue_bounds data hadm τ hτ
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
  refine eq_of_open_quotients (fun J => J.IsHomogeneous grading) hbasis _ _ ?_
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
    have hw := hτ.2.1 j.1 j.2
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
    have hfin := (hτ.1.1.1 U hU).preimage hf.injOn
    simpa [f, Set.preimage] using hfin
  obtain ⟨PQ, s, K, hPQ, htQ⟩ := finitePoint_reduction deg (fun j : Index => τ j.1 j.2)
    hτ_hom (fun j => hτ.2.2 j.1 j.2) hτ_fin J hJ_open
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
  have hcol (q : ℕ) (i : I) (m : ℤ) (c : I) :
      f (col τ q i m c) = TLetter deg DQ CQ s K τQ q i m c := by
    unfold col
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm, TLetter_apply_nonneg q i m hm c]
      split <;> simp
    · have hn := not_le.mp hm
      rw [ite_eq_right hm, TLetter_apply_neg q i m hn c]
      dsimp only [second, residue]
      rw [ite_eq_left hn, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc,
        heval2 (toLex (q,i)) (((-m - 1).toNat), j), hsign]
      rfl
  have he (c : I) : f (second τ (toLex (k,a)) (-1) c) =
      letterCoeff deg DQ CQ s K τQ k a c := by
    have hz := congrFun (congrFun (loopShift_TLetter hPQ hrelQ htQ k a) 0) c
    rw [loopShift_apply] at hz
    simp only [zero_sub, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      TLetter_apply_nonneg _ _ 0 le_rfl] at hz
    have hc := hcol k a (-1) c
    simp only [col, show ¬ (0 : ℤ) ≤ -1 by decide, ite_false] at hc
    rw [hc]
    simpa [eq_comm, show (0 : ℤ) ≠ (k : ℤ) + 1 by omega] using hz
  have hls := congrFun (congrFun (loopShift_TLetter hPQ hrelQ htQ k a) n) b
  rw [loopShift_apply] at hls
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hls
  change f _ = f _
  simp only [map_add, map_sum, map_mul, he, hcol]
  exact hls

end HodgeAtoms.FormalRuling
