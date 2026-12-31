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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_inverse_completed
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- In an open quotient at a finite reduction of a displacement, the two-letter derivatives are the word evaluations. The residue of a tangent column is the leading coefficient and the constant term of the inverse is the input constant minus the sum against the lowered leading coefficients. -/
theorem ruling_mod_lead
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
        let invCol (t : Loop) (l : Index) (n : ℤ) (a : I) :=
          if 0 ≤ n ∧ n < (l.1 : ℤ) then
            -second t (toLex (l.1 - n.toNat - 1, l.2)) (-1) a else 0
        let invTerm (t v : Loop) (n : ℤ) (a : I) (l : Index) :=
          v l.1 l.2 * invCol t l n a
        let inv (t v : Loop) : Loop := v + fun n a => ∑' l, invTerm t v n a l
        exact (∀ τ ∈ displacements, ∀ (J : Ideal R) [J.IsTwoSided], IsOpen (J : Set R) →
          ∀ [Algebra ℂ (R ⧸ J)] [Module ℚ (R ⧸ J)]
            (PQ : ZMod 2 → AddSubgroup (R ⧸ J)) (s : Finset Index) (K : ℕ),
          let f := Ideal.Quotient.mk J
          let DQ := fun a c => f (algebraMap ℂ R (dual (Pi.single a 1) c))
          let CQ := fun w => f (C w)
          let τQ := fun x : Index => f (τ x.1 x.2)
          IsSuperParity PQ → FinitePoint PQ deg s K τQ →
          WordRelations one deg (fun i j => f (algebraMap ℂ R (g i j))) DQ CQ ∧
          (∀ l j, f (eval (D l (D j F)) τ) = wordEval deg CQ s K τQ [l,j]) ∧
          (∀ l a, f (second τ l (-1) a) = lead deg DQ CQ s K τQ l a) ∧
          (∀ u ∈ P, (∀ x : Index, x ∉ s → f (u x.1 x.2) = 0) → ∀ a,
            f (inv τ u 0 a) = f (u 0 a) -
              ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
                f (u x.1 x.2) * lead deg DQ CQ s K τQ (lower x) a))) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries residue gradient graph second col invCol invTerm inv
  classical
  intro τ hτ J hJ hJ_open algQ modQ PQ s K f DQ CQ τQ hPQ htQ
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
  have he (k : ℕ) (a c : I) : f (second τ (toLex (k,a)) (-1) c) =
      letterCoeff deg DQ CQ s K τQ k a c := by
    have hz := congrFun (congrFun (loopShift_TLetter hPQ hrelQ htQ k a) 0) c
    rw [loopShift_apply] at hz
    simp only [zero_sub, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      TLetter_apply_nonneg _ _ 0 le_rfl] at hz
    have hc := hcol k a (-1) c
    simp only [col, show ¬ (0 : ℤ) ≤ -1 by decide, ite_false] at hc
    rw [hc]
    simpa [eq_comm, show (0 : ℤ) ≠ (k : ℤ) + 1 by omega] using hz
  have hl (l : Index) (a : I) : f (second τ l (-1) a) = lead deg DQ CQ s K τQ l a := by
    obtain ⟨k,b⟩ := l
    exact (he k b a).trans (letterCoeff_eq_lead hrelQ s K τQ k b a)
  refine ⟨hrelQ, heval2, hl, ?_⟩
  intro u hu hsu a
  have hin := ((ruling_inverse_completed data hadm τ hτ u hu).2.1 0 a).hasSum
  have hz (x : Index) (hx : x ∉ s) : invTerm τ u 0 a x ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (u x.1 x.2 * invCol τ x 0 a) = 0
    rw [map_mul, hsu x hx, zero_mul]
  change f (u 0 a + ∑' x, invTerm τ u 0 a x) = _
  rw [map_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg (f (u 0 a) + ·)
  refine (hasSum_mod_open hin J hJ_open s hz).trans (Finset.sum_congr rfl ?_)
  intro x _
  obtain ⟨k,b⟩ := x
  change f (invTerm τ u 0 a (toLex (k,b))) =
    -(if k = 0 then 0 else f (u k b) * lead deg DQ CQ s K τQ (lower (toLex (k,b))) a)
  rw [lower_toLex]
  change f (u k b * (if 0 ≤ (0 : ℤ) ∧ 0 < (k : ℤ) then
    -second τ (toLex (k - (0 : ℤ).toNat - 1, b)) (-1) a else 0)) = _
  cases k <;> simp [hl]

end HodgeAtoms.FormalRuling
