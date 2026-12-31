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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_mod_lead
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.finitePoint_pair_reduction
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.path
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.calculus
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- The inverse at a displacement recovers its leading unit column in degree zero. Every other displacement with this same inverse constant has the same Hessian. -/
theorem ruling_path_hessian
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
        exact (∀ t ∈ displacements, ∀ u ∈ displacements,
          (∀ a, inv t t 0 a = second t (toLex (0,one)) (-1) a) ∧
          ((∀ a, inv t u 0 a = second t (toLex (0,one)) (-1) a) → second u = second t))) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries residue gradient graph second col invCol invTerm inv
  classical
  intro t ht u hu
  let : GradedRing grading := SupercommutativeRing.graded (A := R)
  have hletter (j : Index) : letterDeg deg j = (deg (ofLex j).2 : ℤ) := by
    have hη : toLex ((ofLex j).1, (ofLex j).2) = j := by
      rw [Prod.mk.eta]
      exact toLex_ofLex j
    have h := letterDeg_toLex deg (ofLex j).1 (ofLex j).2
    rw [hη] at h
    exact h
  have hsd : ∀ x : Index, (letterDeg deg x : ZMod 2) = signDegree x.2 := by
    intro x
    rw [hletter x]
    simp only [signDegree]
    exact Int.cast_natCast _
  have hom (τ : Loop) (hτ : τ ∈ displacements) (j : Index) :
      ∃ m : ℤ, τ j.1 j.2 ∈ grading (m, letterDeg deg j) := by
    refine ⟨2 - (deg j.2 : ℤ) - 2 * (j.1 : ℤ), ?_⟩
    have hw := hτ.2.1 j.1 j.2
    have hpar : (0 : ZMod 2) - signDegree j.2 = (letterDeg deg j : ZMod 2) := by
      rw [zero_sub, ZMod.neg_eq_self_mod_two, hsd]
    simpa only [hpar] using hw
  have fin (τ : Loop) (hτ : τ ∈ displacements) (U : Set R) (hU : U ∈ nhds (0 : R)) :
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
  have step (J : Ideal R) [J.IsTwoSided] (ho : IsOpen (J : Set R)) :
      let f := Ideal.Quotient.mk J
      (∀ a, f (inv t t 0 a) = f (second t (toLex (0,one)) (-1) a)) ∧
      ((∀ a, inv t u 0 a = second t (toLex (0,one)) (-1) a) →
        ∀ l j, f (eval (D l (D j F)) u) = f (eval (D l (D j F)) t)) := by
    intro f
    let : Algebra ℂ (R ⧸ J) := (f.comp (algebraMap ℂ R)).toAlgebra' fun c x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change f (algebraMap ℂ R c) * f r = f r * f (algebraMap ℂ R c)
      rw [← map_mul, ← map_mul, Algebra.commutes]
    let : Module ℚ (R ⧸ J) :=
      (((f.comp (algebraMap ℂ R)).comp (algebraMap ℚ ℂ)).toAlgebra' fun q x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (algebraMap ℂ R (algebraMap ℚ ℂ q)) * f r =
          f r * f (algebraMap ℂ R (algebraMap ℚ ℂ q))
        rw [← map_mul, ← map_mul, Algebra.commutes]).toModule
    obtain ⟨PQ,s,K,hPQ,htQ,huQ,hnil⟩ := finitePoint_pair_reduction deg
      (fun j : Index => t j.1 j.2) (hom t ht) (fun j => ht.2.2 j.1 j.2) (fin t ht)
      (fun j : Index => u j.1 j.2) (hom u hu) (fun j => hu.2.2 j.1 j.2) (fin u hu) J ho
    obtain ⟨hr,hT,hL,hi⟩ := ruling_mod_lead data hadm t ht J ho PQ s K hPQ htQ
    obtain ⟨_,hU,_,_⟩ := ruling_mod_lead data hadm u hu J ho PQ s K hPQ huQ
    let T := fun x : Index => f (t x.1 x.2)
    let U := fun x : Index => f (u x.1 x.2)
    let DQ := fun a c => f (algebraMap ℂ R (dual (Pi.single a 1) c))
    let CQ := fun w => f (C w)
    have hc (a : I) : f (inv t t 0 a) = f (second t (toLex (0,one)) (-1) a) := by
      rw [hi t ht.1 htQ.supp a, hL]
      exact sub_eq_iff_eq_add.mpr (lead_one hPQ hr htQ a).symm
    refine ⟨hc, ?_⟩
    intro h l j
    have hzero (a : I) : (U-T) (toLex (0,a)) = ∑ x ∈ s,
        if (ofLex x).1 = 0 then 0 else (U-T) x * lead deg DQ CQ s K T (lower x) a := by
      have he := (congrArg f (h a)).trans (hc a).symm
      rw [hi u hu.1 huQ.supp a, hi t ht.1 htQ.supp a] at he
      refine (sub_eq_sub_iff_sub_eq_sub.mp he).trans ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : (ofLex x).1 = 0
      · simp only [hx, ite_true, sub_zero]
      · simp only [hx, ite_false, Pi.sub_apply, sub_mul]
        <;> rfl
    have hp := wordEval_path hPQ hr htQ (w := U-T)
      (fun x => (PQ _).sub_mem (huQ.mem x) (htQ.mem x))
      (fun x hx => by change f (u x.1 x.2) - f (t x.1 x.2) = 0
                      rw [huQ.supp x hx,htQ.supp x hx,sub_zero]) hnil hzero l j
    change wordEval deg CQ s K (T + (U-T)) [l,j] = wordEval deg CQ s K T [l,j] at hp
    rw [add_sub_cancel] at hp
    exact (hU l j).trans (hp.trans (hT l j).symm)
  constructor
  · intro a
    exact eq_of_open_quotients (fun J => J.IsHomogeneous grading) hadm.1 _ _
      fun J _ _ ho => (step J ho).1 a
  intro h
  funext l
  exact congrArg residue (show (fun j => eval (D l (D j F)) u) = (fun j => eval (D l (D j F)) t) from by
      funext j
      exact eq_of_open_quotients (fun J => J.IsHomogeneous grading) hadm.1 _ _
        fun J _ _ ho => (step J ho).2 h l j)

end HodgeAtoms.FormalRuling
