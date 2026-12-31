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

/-- Shifting a positive loop preserves positivity and commutes with the solution operator at any loop. -/
theorem ruling_shift_solution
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
        exact (∀ τ : Loop, ∀ v ∈ P, z v ∈ P ∧ z (M τ v) = M τ (z v))) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries residue gradient graph second solutionTerm M
  classical
  intro τ v hv
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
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
