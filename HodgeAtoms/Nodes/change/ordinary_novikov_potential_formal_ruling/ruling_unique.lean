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
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_displacement
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_inverse_laws
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_inverse_completed
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_inverse_constant
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_shift_solution
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_path_hessian
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_projection_equiv
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_graph_dilaton
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.primary_recovery
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.primary_of_displacement
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.unit_from_inverse
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- Every graph point has a unique presentation as the shifted fundamental solution of a primary on a normalized unit. -/
theorem ruling_unique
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
        let solutionTerm (τ v : Loop) (n : ℤ) (a : I) (l : Index) : R :=
          v l.1 l.2 * second τ (0, l.2) (n - l.1) a
        let M (τ v : Loop) : Loop :=
          v + fun n a => ∑' l, solutionTerm τ v n a l
        exact (∀ t ∈ displacements,
            ∃! p : primaries × units, graph t = z (M p.1.1 p.2.1))) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second solutionTerm M
  classical
  intro t ht
  let invCol (t : Loop) (l : Index) (n : ℤ) (a : I) :=
    if 0 ≤ n ∧ n < (l.1 : ℤ) then
      -second t (toLex (l.1 - n.toNat - 1, l.2)) (-1) a else 0
  let invTerm (t v : Loop) (n : ℤ) (a : I) (l : Index) :=
    v l.1 l.2 * invCol t l n a
  let inv (t v : Loop) : Loop := v + fun n a => ∑' l, invTerm t v n a l
  let q := z unit + t
  let w := inv t q
  let v : Loop := fun n a => if n < 0 then 0 else w (n+1) a
  let τ : Loop := fun n a => if n = 0 then second t (toLex (0,one)) (-1) a else 0
  have hτ : τ ∈ primaries := ruling_primary_of_displacement data hadm t ht
  have hv : v ∈ units := ruling_unit_from_inverse data hadm t ht
  have hq : q ∈ P := by
    have hg : completed (graph t) := (ruling_displacement data hadm t ht).2.2.2.1
    have hp : pos q = q := by
      funext n a
      change (if n < 0 then 0 else q n a) = q n a
      split_ifs with hn
      · have he := congrFun (congrFun ht.1.2 n) a
        dsimp only [pos] at he
        rw [if_pos hn] at he
        change 0 = (if n - 1 = 0 ∧ a = one then (1 : R) else 0) + t n a
        rw [if_neg (by omega),zero_add,he]
      · rfl
    have hpg : pos (graph t) = q := by
      rw [← hp]
      funext n a
      change (if n < 0 then 0 else q n a + gradient t n a) =
        if n < 0 then 0 else q n a
      by_cases hn : n < 0
      · simp only [hn,ite_true]
      · simp only [hn,ite_false,gradient,residue,add_zero]
    refine ⟨?_,hp⟩
    rw [← hpg]
    constructor
    · intro U hU
      refine (hg.1 U hU).subset ?_
      intro x hx
      change (if x.1 < 0 then 0 else graph t x.1 x.2) ∉ U at hx
      split_ifs at hx
      · exact (hx (mem_of_mem_nhds hU)).elim
      · exact hx
    · obtain ⟨W,hW⟩ := hg.2
      refine ⟨W,fun n a => ?_⟩
      dsimp only [pos]
      split_ifs
      · exact zero_mem _
      · exact hW n a
  have hw : w ∈ P := (ruling_inverse_completed data hadm t ht q hq).2.2
  have hw0 (a : I) : w 0 a = 0 := by
    exact (ruling_inverse_constant data hadm t ht t ht.1 a).trans
      (sub_eq_zero.mpr ((ruling_path_hessian data hadm t ht t ht).1 a))
  have hz : z v = w := by
    funext n a
    change (if n - 1 < 0 then 0 else w (n - 1 + 1) a) = w n a
    split_ifs with hn
    · by_cases he : n = 0
      · exact he.symm ▸ (hw0 a).symm
      have h := congrFun (congrFun hw.2 n) a
      dsimp only [pos] at h
      rw [if_pos (by omega)] at h
      exact h
    · rw [sub_add_cancel]
  have he : second τ = second t := by
    refine (ruling_path_hessian data hadm t ht τ hτ.1).2 fun a => ?_
    change τ 0 a + ∑' l, invTerm t τ 0 a l = second t (toLex (0,one)) (-1) a
    have hzero : invTerm t τ 0 a = 0 := by
      funext l
      by_cases h : (l.1 : ℤ) = 0
      · simp [invTerm,invCol,h]
      · simp only [invTerm,τ,if_neg h, zero_mul,Pi.zero_apply]
    rw [hzero]
    simp [τ]
  have hM : M τ w = M t w := by
    funext n a
    dsimp only [M,solutionTerm]
    rw [he]
  have hex : graph t = z (M τ v) := by
    have h1 : graph t = M t w := (ruling_graph_dilaton data hadm t ht).trans
      (ruling_inverse_laws data hadm t ht q hq).2.symm
    have h3 : z (M τ v) = M τ (z v) := (ruling_shift_solution data hadm τ v hv.1).2
    rw [h1,h3,hz,hM]
  refine ⟨(⟨τ,hτ⟩,⟨v,hv⟩),hex,?_⟩
  rintro ⟨⟨σ,hσ⟩,⟨u,hu⟩⟩ huq
  change graph t = z (M σ u) at huq
  have hs : σ = τ := by
    funext n a
    by_cases hn : n = 0
    · subst n
      exact (ruling_primary_recovery data hadm σ hσ u hu t ht huq a).trans
        (ruling_primary_recovery data hadm τ hτ v hv t ht hex a).symm
    exact (hσ.2 n hn a).trans (hτ.2 n hn a).symm
  subst σ
  have hm : M τ u = M τ v := by
    funext n a
    have h := congrFun (congrFun (huq.symm.trans hex) (n+1)) a
    dsimp only [z] at h
    rw [add_sub_cancel_right] at h
    exact h
  have huv : u = v := (ruling_projection_equiv data hadm τ hτ.1).1.injOn hu.1 hv.1
    (congrArg pos hm)
  exact Prod.ext rfl (Subtype.ext huv)

end HodgeAtoms.FormalRuling
