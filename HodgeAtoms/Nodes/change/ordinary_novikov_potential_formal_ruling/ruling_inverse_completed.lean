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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.completed_column_sum
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- For every displacement the positive projection of the fundamental solution and its triangular inverse formula preserve completed positive loops. Both correction sums converge coordinatewise. -/
theorem ruling_inverse_completed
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
        exact (∀ t ∈ displacements, ∀ v ∈ P,
            ((∀ n a, Summable (solutionTerm t v n a)) ∧ pos (M t v) ∈ P) ∧
            ((∀ n a, Summable (invTerm t v n a)) ∧ inv t v ∈ P))) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second hessTerm tangent
    solutionTerm M invCol invTerm inv τ hτ v hv
  classical
  obtain ⟨_, _, _, _, _, hs⟩ := ruling_residue_bounds data hadm τ hτ
  have hsol : (∀ n a, Summable (solutionTerm τ v n a)) ∧ completed (M τ v) := by
    refine completed_column_sum deg hadm
      (fun l n a => second τ (toLex (0, l.2)) (n - l.1) a) ?_ v hv.1
    intro l
    obtain ⟨⟨hfin, _⟩, hw⟩ := hs (toLex (0, l.2))
    have hm := fun (n : ℤ) (a : I) => hw (n - l.1) a
    change ∀ (n : ℤ) (a : I), second τ (toLex (0, l.2)) (n - l.1) a ∈
      grading ((deg l.2 : ℤ) + 2 * (0 : ℤ) - deg a - 2 * (n - l.1),
        signDegree l.2 - signDegree a) at hm
    simp only [mul_zero, add_zero] at hm
    have he (n : ℤ) (a : I) :
        (deg l.2 : ℤ) + 2 * (l.1 : ℤ) - deg a - 2 * n =
          deg l.2 - (deg a : ℤ) - 2 * (n - l.1) := by omega
    refine ⟨⟨?_, ⟨{((deg l.2 : ℤ) + 2 * (l.1 : ℤ), (deg l.2 : ZMod 2))}, ?_⟩⟩, ?_⟩
    · intro U hU
      exact (hfin U hU).preimage (f := fun j : ℤ × I => (j.1 - (l.1 : ℤ), j.2))
        (Function.Injective.injOn (by
          intro x y h
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h
          exact Prod.ext (sub_left_inj.mp h₁) h₂))
    · intro n a
      simp only [Finset.mem_singleton, iSup_iSup_eq_left, he]
      exact hm n a
    · intro n a
      simp only [he]
      exact hm n a
  have hc (l : Index) : completed (invCol τ l) ∧
      ofWeight ((deg l.2 : ℤ) + 2 * (l.1 : ℤ), signDegree l.2) (invCol τ l) := by
    have hwt : ofWeight ((deg l.2 : ℤ) + 2 * (l.1 : ℤ), signDegree l.2) (invCol τ l) := by
      intro n a
      unfold invCol
      split
      · rename_i h
        have hh := (hs (toLex (l.1 - n.toNat - 1, l.2))).2 (-1) a
        change second τ (toLex (l.1 - n.toNat - 1, l.2)) (-1) a ∈
          grading ((deg l.2 : ℤ) + 2 * ((l.1 - n.toNat - 1 : ℕ) : ℤ) - deg a - 2 * (-1),
            signDegree l.2 - signDegree a) at hh
        rw [show (deg l.2 : ℤ) + 2 * ((l.1 - n.toNat - 1 : ℕ) : ℤ) - deg a - 2 * (-1) =
          (deg l.2 : ℤ) + 2 * (l.1 : ℤ) - deg a - 2 * n by omega] at hh
        exact neg_mem hh
      · exact zero_mem _
    refine ⟨⟨?_, ⟨{((deg l.2 : ℤ) + 2 * (l.1 : ℤ), signDegree l.2)}, ?_⟩⟩, hwt⟩
    · intro U hU
      refine ((Set.finite_Icc (0 : ℤ) (l.1 : ℤ)).prod (Set.finite_univ : (Set.univ : Set I).Finite)).subset ?_
      rintro ⟨k,b⟩ hk
      change invCol τ l k b ∉ U at hk
      by_cases h : 0 ≤ k ∧ k < (l.1 : ℤ)
      · exact ⟨⟨h.1, h.2.le⟩, Set.mem_univ _⟩
      · exact (hk (by rw [show invCol τ l k b = 0 from ite_eq_right h]; exact mem_of_mem_nhds hU)).elim
    · intro n a
      simp only [Finset.mem_singleton, iSup_iSup_eq_left]
      exact hwt n a
  obtain ⟨hi, hci⟩ := completed_column_sum deg hadm (invCol τ) hc v hv.1
  refine ⟨⟨hsol.1, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨hi, hci, ?_⟩⟩
  · intro U hU
    refine (hsol.2.1 U hU).subset ?_
    rintro ⟨k,b⟩ hk
    change pos (M τ v) k b ∉ U at hk
    unfold pos at hk
    split at hk
    · exact (hk (mem_of_mem_nhds hU)).elim
    · exact hk
  · obtain ⟨W, hw⟩ := hsol.2.2
    refine ⟨W, fun k b => ?_⟩
    unfold pos
    split
    · exact zero_mem _
    · exact hw k b
  · funext k b
    by_cases hk : k < 0 <;> simp [pos, hk]
  · funext k b
    by_cases hk : k < 0
    · have hvk := congrFun (congrFun hv.2 k) b
      simp only [pos, ite_eq_left hk] at hvk
      unfold pos
      rw [ite_eq_left hk]
      change 0 = v k b + ∑' l, invTerm τ v k b l
      simp only [invTerm, invCol, not_le.mpr hk, false_and, ite_false, mul_zero, tsum_zero, add_zero]
      exact hvk
    · exact ite_eq_right hk

end HodgeAtoms.FormalRuling
