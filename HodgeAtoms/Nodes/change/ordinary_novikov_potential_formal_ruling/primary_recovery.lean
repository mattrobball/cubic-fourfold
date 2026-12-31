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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_primary_hessian
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_primary_shift
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- At a primary on a normalized unit, the power-zero coefficient is recovered from the second residue column of any displacement with the same graph point. -/
theorem ruling_primary_recovery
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
        exact (∀ τ ∈ primaries, ∀ v ∈ units, ∀ t ∈ displacements,
            graph t = z (M τ v) → ∀ b, τ 0 b = second t (toLex (0, one)) (-1) b)) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second hessTerm tangent
    solutionTerm M
  classical
  intro τ hτ v hv t ht hg b
  letI : GradedRing grading := SupercommutativeRing.graded (A := R)
  have hposgraph : pos (graph t) - z unit = t := by
    funext n a
    rw [Pi.sub_apply, Pi.sub_apply]
    dsimp only [pos]
    by_cases hn : n < 0
    · rw [if_pos hn]
      have ht0 : t n a = 0 := by
        have h := congrFun (congrFun ht.1.2 n) a
        dsimp only [pos] at h
        rw [if_pos hn] at h
        exact h.symm
      have hz0 : z unit n a = 0 := by
        dsimp only [z, unit]
        have hne : n - 1 ≠ 0 := by omega
        simp [hne]
      simp [ht0, hz0]
    · rw [if_neg hn]
      have hgrad0 : gradient t n a = 0 := by
        dsimp only [gradient, residue]
        rw [if_neg hn]
      have hgraphn : graph t n a = z unit n a + t n a := by
        calc
          graph t n a = z unit n a + t n a + gradient t n a := rfl
          _ = z unit n a + t n a + 0 := by rw [hgrad0]
          _ = z unit n a + t n a := add_zero _
      rw [hgraphn]
      exact add_sub_cancel_left _ _
  have hzM : pos (z (M τ v)) - z unit = t := by
    rw [← hg]
    exact hposgraph
  have hmem : pos (z (M τ v)) - z unit ∈ displacements := by
    rw [hzM]
    exact ht
  have hsecond : second t = second τ := by
    have h := ruling_primary_hessian data hadm τ hτ v hv hmem
    dsimp only at h
    rw [hzM] at h
    exact h
  have hMunit (n : ℤ) (c : I) :
      M τ unit n c = unit n c + second τ (toLex (0, one)) n c := by
    change unit n c + ∑' l : Index, solutionTerm τ unit n c l = _
    congr 1
    rw [tsum_eq_single (toLex (0, one))]
    · simp only [solutionTerm, unit]
      change (if ((0 : ℕ) : ℤ) = 0 ∧ one = one then (1 : R) else 0) *
        second τ (toLex (0, one)) (n - (0 : ℕ)) c = second τ (toLex (0, one)) n c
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
  have hshift_eq : M τ unit (-1) b = τ 0 b := by
    have h : z (M τ unit) 0 b = graph τ 0 b :=
      congrFun (congrFun (ruling_primary_shift data hadm τ hτ).1 0) b
    have hgrad0 : gradient τ 0 b = 0 := by
      dsimp only [gradient, residue]
      rw [if_neg (show ¬ (0 : ℤ) < 0 by omega)]
    have hz0 : z unit 0 b = 0 := by
      dsimp only [z, unit]
      simp
    have hgraph0 : graph τ 0 b = τ 0 b := by
      calc
        graph τ 0 b = z unit 0 b + τ 0 b + gradient τ 0 b := rfl
        _ = 0 + τ 0 b + 0 := by rw [hz0, hgrad0]
        _ = τ 0 b := by rw [zero_add, add_zero]
    rw [hgraph0] at h
    dsimp only [z] at h
    have hsub : (0 : ℤ) - 1 = -1 := by omega
    rw [hsub] at h
    exact h
  have hMunit0 : M τ unit (-1) b = second τ (toLex (0, one)) (-1) b := by
    have h := hMunit (-1) b
    have hu : unit (-1) b = 0 := by
      dsimp only [unit]
      have hne : (-1 : ℤ) ≠ 0 := by norm_num
      simp [hne]
    rw [hu, zero_add] at h
    exact h
  have hτb : τ 0 b = second τ (toLex (0, one)) (-1) b := by
    rw [← hshift_eq, hMunit0]
  calc
    τ 0 b = second τ (toLex (0, one)) (-1) b := hτb
    _ = second t (toLex (0, one)) (-1) b :=
      congrFun (congrFun (congrFun hsecond.symm (toLex (0, one))) (-1)) b

end HodgeAtoms.FormalRuling
