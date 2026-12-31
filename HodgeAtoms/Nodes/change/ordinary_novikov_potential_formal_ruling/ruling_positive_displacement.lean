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
import TauCeti.Data.ZMod.Two
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_primary
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_residue_bounds
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- The positive projection of the shifted fundamental solution at a primary on a normalized unit, minus the dilaton shift, is a displacement. -/
theorem ruling_positive_displacement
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
        exact (∀ τ ∈ primaries, ∀ v ∈ units,
            pos (z (M τ v)) - z unit ∈ displacements)) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second hessTerm tangent
    solutionTerm M τ hτ v hv
  classical
  let _ : GradedRing grading := SupercommutativeRing.graded (A := R)
  have hbasis := hadm.1
  have hcomp := hadm.2.1
  have hconst := hadm.2.2.1
  have hodd0 := hadm.2.2.2
  have hclosed : ∀ w : ℤ × ZMod 2, IsClosed (grading w : Set R) := fun w => (hcomp w).isClosed
  have hτD : τ ∈ displacements := hτ.1
  have hτP : τ ∈ P := hτD.1
  have hτwt : ofWeight (2, 0) τ := hτD.2.1
  have hτsmall : small τ := hτD.2.2
  have hτzero : ∀ n ≠ 0, ∀ a, τ n a = 0 := hτ.2
  have hvP : v ∈ P := hv.1
  have hvwt : ofWeight (0, 0) v := hv.2.1
  have hvsmall : small (v - unit) := hv.2.2
  have hdeg_one : deg one = 0 := data.rel.deg_one
  have hunit_wt : ofWeight (0, 0) unit := by
    intro n a
    dsimp only [unit]
    split_ifs with hna
    · obtain ⟨hn, ha⟩ := hna
      have hpar : signDegree one = 0 := by
        change (deg one : ZMod 2) = 0
        simp [hdeg_one]
      have harg : ((0 : ℤ) - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a) = (0, 0) := by
        apply Prod.ext
        · rw [hn, ha, hdeg_one]
          simp
        · rw [ha, hpar]
          simp
      rw [harg]
      simpa only [map_one] using hconst (1 : ℂ)
    · exact zero_mem _
  have hunit_pos : pos unit = unit := by
    funext n a
    dsimp only [pos, unit]
    by_cases hn : n < 0
    · have hn0 : n ≠ 0 := by omega
      simp [hn, hn0]
    · simp [hn]
  have hpos_add : ∀ f g : Loop, pos (f + g) = pos f + pos g := by
    intro f g
    funext n a
    change pos (f + g) n a = pos f n a + pos g n a
    simp only [pos]
    by_cases hn : n < 0
    · simp [hn]
    · simp [hn]
      rfl
  have hpos_sub : ∀ f g : Loop, pos (f - g) = pos f - pos g := by
    intro f g
    funext n a
    change pos (f - g) n a = pos f n a - pos g n a
    simp only [pos]
    by_cases hn : n < 0
    · simp [hn]
    · simp [hn]
      rfl
  have hpos_idem : ∀ f : Loop, pos (pos f) = pos f := by
    intro f
    funext n a
    dsimp only [pos]
    by_cases hn : n < 0 <;> simp [hn]
  have hunit_comp : completed unit := by
    refine ⟨?_, {((0 : ℤ), (0 : ZMod 2))}, ?_⟩
    · intro U hU
      refine (Set.finite_singleton (((0 : ℤ), one))).subset ?_
      intro j hj
      by_contra hne
      have hval : unit j.1 j.2 = 0 := by
        dsimp only [unit]
        split_ifs with h
        · exfalso
          apply hne
          exact Prod.ext h.1 h.2
        · rfl
      simp only [Set.mem_setOf_eq] at hj
      rw [hval] at hj
      exact hj (mem_of_mem_nhds hU)
    · intro n x
      dsimp only [unit]
      split_ifs with h
      · obtain ⟨hn, hx⟩ := h
        have hdeg : deg x = 0 := by rw [hx, hdeg_one]
        have hpar : signDegree x = 0 := by
          change (deg x : ZMod 2) = 0
          simp [hdeg]
        have hw : ((0 : ℤ) - (deg x : ℤ) - 2 * n, (0 : ZMod 2) - signDegree x) = (0, 0) := by
          apply Prod.ext
          · rw [hn, hdeg]
            simp
          · rw [hpar]
            simp
        simp only [Finset.mem_singleton, iSup_iSup_eq_left]
        rw [hw]
        simpa only [map_one] using hconst (1 : ℂ)
      · simp only [Finset.mem_singleton, iSup_iSup_eq_left]
        exact zero_mem _
  have hunit_P : unit ∈ P := ⟨hunit_comp, hunit_pos⟩
  have completed_pos : ∀ a : Loop, completed a → completed (pos a) := by
    intro a ha
    obtain ⟨ha_fin, Wa, ha_W⟩ := ha
    refine ⟨?_, Wa, ?_⟩
    · intro U hU
      have hU0 : (0 : R) ∈ U := mem_of_mem_nhds hU
      refine (ha_fin U hU).subset ?_
      intro j hj
      simp only [Set.mem_setOf_eq] at hj ⊢
      dsimp only [pos] at hj
      split_ifs at hj with hn
      · exact absurd hU0 hj
      · exact hj
    · intro n x
      dsimp only [pos]
      split_ifs with hn
      · exact zero_mem _
      · exact ha_W n x
  have completed_z : ∀ a : Loop, completed a → completed (z a) := by
    intro a ha
    obtain ⟨ha_fin, Wa, ha_W⟩ := ha
    refine ⟨?_, Wa.image (fun w : ℤ × ZMod 2 => (w.1 + 2, w.2)), ?_⟩
    · intro U hU
      refine (ha_fin U hU).preimage (f := fun j : ℤ × I => (j.1 - 1, j.2))
        (Function.Injective.injOn ?_)
      intro x y hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      exact Prod.ext (by omega) h2
    · intro n x
      dsimp only [z]
      rw [Finset.iSup_finset_image]
      have hcongr : (⨆ w ∈ Wa, grading ((w.1 + 2) - (deg x : ℤ) - 2 * n, w.2 - signDegree x)) =
          (⨆ w ∈ Wa, grading (w.1 - (deg x : ℤ) - 2 * (n - 1), w.2 - signDegree x)) := by
        refine iSup_congr fun w => iSup_congr fun hw => ?_
        exact congrArg grading (Prod.ext (by ring) rfl)
      rw [hcongr]
      exact ha_W (n - 1) x
  have completed_sub : ∀ a b : Loop, completed a → completed b → completed (a - b) := by
    intro a b ha hb
    obtain ⟨ha_fin, Wa, ha_W⟩ := ha
    obtain ⟨hb_fin, Wb, hb_W⟩ := hb
    refine ⟨?_, Wa ∪ Wb, ?_⟩
    · intro U hU
      obtain ⟨J, hJts, hJhom, hJo, hJsub⟩ := hbasis U hU
      have _ : J.IsTwoSided := hJts
      have hJnhds : (J : Set R) ∈ nhds (0 : R) := hJo.mem_nhds J.zero_mem
      refine ((ha_fin (J : Set R) hJnhds).union (hb_fin (J : Set R) hJnhds)).subset ?_
      intro j hj
      by_contra hnot
      apply hj
      apply hJsub
      have haJ : a j.1 j.2 ∈ J := by
        by_contra hna
        exact hnot (Or.inl hna)
      have hbJ : b j.1 j.2 ∈ J := by
        by_contra hnb
        exact hnot (Or.inr hnb)
      exact J.sub_mem haJ hbJ
    · intro n c
      let F : Finset (ℤ × ZMod 2) → AddSubgroup R := fun S =>
        ⨆ w ∈ S, grading (w.1 - (deg c : ℤ) - 2 * n, w.2 - signDegree c)
      have hle : ∀ S : Finset (ℤ × ZMod 2), S ⊆ Wa ∪ Wb → F S ≤ F (Wa ∪ Wb) := by
        intro S hS
        refine iSup_le fun w => iSup_le fun hw => ?_
        exact le_iSup₂_of_le w (hS hw) le_rfl
      have ha' : a n c ∈ F (Wa ∪ Wb) := hle Wa Finset.subset_union_left (ha_W n c)
      have hb' : b n c ∈ F (Wa ∪ Wb) := hle Wb Finset.subset_union_right (hb_W n c)
      exact (F (Wa ∪ Wb)).sub_mem ha' hb'
  let w : Loop := v - unit
  have hw_pos : pos w = w := by
    dsimp only [w]
    rw [hpos_sub, hvP.2, hunit_pos]
  have hw_comp : completed w := completed_sub v unit hvP.1 hunit_comp
  have hwP : w ∈ P := ⟨hw_comp, hw_pos⟩
  have ofWeight_add : ∀ (W : ℤ × ZMod 2) (a b : Loop),
      ofWeight W a → ofWeight W b → ofWeight W (a + b) := by
    intro W a b ha hb n x
    exact (grading _).add_mem (ha n x) (hb n x)
  have ofWeight_sub : ∀ (W : ℤ × ZMod 2) (a b : Loop),
      ofWeight W a → ofWeight W b → ofWeight W (a - b) := by
    intro W a b ha hb n x
    exact (grading _).sub_mem (ha n x) (hb n x)
  have hw_wt : ofWeight (0, 0) w := ofWeight_sub (0, 0) v unit hvwt hunit_wt
  have hw_small : small w := hvsmall
  obtain ⟨hsumm, hunit_graph, hshift⟩ := ruling_primary data hadm τ hτ
  obtain ⟨_, _, _, _, _, hsτ⟩ := ruling_residue_bounds data hadm τ hτ.1
  have hMv_comp : completed (M τ v) := (hsumm v hvP).2
  have hQ_sum_unit : ∀ n a, Summable (solutionTerm τ unit n a) := (hsumm unit hunit_P).1
  have hQ_sum_w : ∀ n a, Summable (solutionTerm τ w n a) := (hsumm w hwP).1
  have hQ_sum_v : ∀ n a, Summable (solutionTerm τ v n a) := (hsumm v hvP).1
  have hQsub : ∀ n a, ∑' l : Index, solutionTerm τ v n a l -
      ∑' l : Index, solutionTerm τ unit n a l = ∑' l : Index, solutionTerm τ w n a l := by
    intro n a
    have hfun : solutionTerm τ w n a = fun l : Index =>
        solutionTerm τ v n a l - solutionTerm τ unit n a l := by
      funext l
      dsimp only [solutionTerm, w]
      rw [Pi.sub_apply, Pi.sub_apply, sub_mul]
    have h1 := ((hQ_sum_v n a).tsum_sub (hQ_sum_unit n a)).symm
    have h2 : (∑' l : Index, solutionTerm τ w n a l) =
        ∑' l : Index, (solutionTerm τ v n a l - solutionTerm τ unit n a l) :=
      tsum_congr (fun l => congrFun hfun l)
    exact h1.trans h2.symm
  have hM_sub : M τ v - M τ unit = M τ w := by
    funext n a
    dsimp only [M]
    change (v n a + ∑' l : Index, solutionTerm τ v n a l) -
      (unit n a + ∑' l : Index, solutionTerm τ unit n a l) =
      w n a + ∑' l : Index, solutionTerm τ w n a l
    calc
      (v n a + ∑' l : Index, solutionTerm τ v n a l) -
          (unit n a + ∑' l : Index, solutionTerm τ unit n a l)
          = (v n a - unit n a) +
            ((∑' l : Index, solutionTerm τ v n a l) -
              (∑' l : Index, solutionTerm τ unit n a l)) := by abel
      _ = w n a + ∑' l : Index, solutionTerm τ w n a l := by
            rw [show v n a - unit n a = w n a from rfl, hQsub n a]
  have hM_split : M τ v = M τ unit + M τ w := by
    rw [← hM_sub]
    abel
  let B : Loop := M τ w
  have hz_add : ∀ f g : Loop, z (f + g) = z f + z g := by
    intro f g
    funext n a
    rfl
  have hunit_graph' : z (M τ unit) = graph τ := hunit_graph
  have hzMv : z (M τ v) = graph τ + z B := by
    rw [hM_split, hz_add, hunit_graph']
  have hzunit_pos : pos (z unit) = z unit := by
    funext n a
    dsimp only [pos, z, unit]
    by_cases hn : n < 0
    · have hn1 : n - 1 ≠ 0 := by omega
      simp [hn, hn1]
    · simp [hn]
  have hpos_τ : pos τ = τ := by
    funext n a
    dsimp only [pos]
    by_cases hn : n < 0
    · have hn0 : n ≠ 0 := by omega
      simp [hn, hτzero n hn0 a]
    · simp [hn]
  have hpos_grad : pos (gradient τ) = 0 := by
    funext n a
    change pos (gradient τ) n a = (0 : R)
    simp only [pos, gradient, residue]
    by_cases hn : n < 0 <;> simp [hn]
  let t : Loop := pos (z (M τ v)) - z unit
  change t ∈ displacements
  have ht_eq : t = τ + pos (z B) := by
    dsimp only [t]
    have hstep : z (M τ v) = z unit + (τ + gradient τ) + z B := by
      rw [hzMv]
      dsimp only [graph]
      abel
    have hposz : pos (z (M τ v)) = z unit + τ + pos (z B) := by
      rw [hstep, hpos_add, hpos_add, hpos_add, hpos_τ, hpos_grad, hzunit_pos]
      abel
    rw [hposz]
    abel
  have htpos : pos t = t := by
    dsimp only [t]
    rw [hpos_sub, hpos_idem, hzunit_pos]
  have ht_comp : completed t := by
    dsimp only [t]
    exact completed_sub (pos (z (M τ v))) (z unit)
      (completed_pos (z (M τ v)) (completed_z (M τ v) hMv_comp))
      (completed_z unit hunit_comp)
  have hsτ0 (l : Index) :
      ofWeight ((deg l.2 : ℤ), signDegree l.2) (second τ ((0, l.2))) := by
    intro n a
    have h := (hsτ ((0, l.2) : Index)).2 n a
    have hw : ((deg l.2 : ℤ) + 2 * ((((0, l.2) : Index).1 : ℕ) : ℤ) - (deg a : ℤ) - 2 * n,
        signDegree l.2 - signDegree a) =
        ((deg l.2 : ℤ) - (deg a : ℤ) - 2 * n, signDegree l.2 - signDegree a) := by
      apply Prod.ext
      · simp
      · rfl
    rw [hw] at h
    exact h
  have hB_wt : ofWeight (0, 0) B := by
    intro n a
    have hsum_mem : (∑' l : Index, w l.1 l.2 *
        second τ ((0, l.2)) (n - l.1) a) ∈
        grading ((0 : ℤ) - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a) := by
      have hterm (l : Index) : w l.1 l.2 *
          second τ ((0, l.2)) (n - l.1) a ∈
          grading ((0 : ℤ) - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a) := by
        have hwl : w l.1 l.2 ∈ grading ((0 : ℤ) - (deg l.2 : ℤ) - 2 * (l.1 : ℤ),
            (0 : ZMod 2) - signDegree l.2) := hw_wt l.1 l.2
        have hsec : second τ ((0, l.2)) (n - l.1) a ∈
            grading ((deg l.2 : ℤ) - (deg a : ℤ) - 2 * (n - l.1),
              signDegree l.2 - signDegree a) := hsτ0 l (n - l.1) a
        have hmul := SetLike.GradedMul.mul_mem hwl hsec
        have hweight : ((0 : ℤ) - (deg l.2 : ℤ) - 2 * (l.1 : ℤ),
            (0 : ZMod 2) - signDegree l.2) +
            ((deg l.2 : ℤ) - (deg a : ℤ) - 2 * (n - l.1),
              signDegree l.2 - signDegree a) =
            ((0 : ℤ) - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a) := by
          apply Prod.ext
          · simp only [Prod.fst_add]
            ring
          · simp only [Prod.snd_add]
            abel
        rwa [hweight] at hmul
      have hsumm_f : Summable (fun l : Index => w l.1 l.2 *
          second τ ((0, l.2)) (n - l.1) a) := by
        simpa only [solutionTerm] using hQ_sum_w n a
      exact HasSum.mem (hclosed _) hterm hsumm_f.hasSum
    have hBfun : B n a = w n a + ∑' l : Index, w l.1 l.2 *
        second τ ((0, l.2)) (n - l.1) a := by
      dsimp only [B, M, solutionTerm]
      rfl
    rw [hBfun]
    exact (grading _).add_mem (hw_wt n a) hsum_mem
  have hzB_wt : ofWeight (2, 0) (z B) := by
    intro n a
    have h := hB_wt (n - 1) a
    have hw : ((2 : ℤ) - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a) =
        ((0 : ℤ) - (deg a : ℤ) - 2 * (n - 1), (0 : ZMod 2) - signDegree a) := by
      apply Prod.ext
      · simp only [Prod.fst]
        ring
      · rfl
    dsimp only [z]
    rw [hw]
    exact h
  have hpos_zB_wt : ofWeight (2, 0) (pos (z B)) := by
    intro n a
    dsimp only [pos]
    split_ifs with hn
    · exact zero_mem _
    · exact hzB_wt n a
  have ht_wt : ofWeight (2, 0) t := by
    rw [ht_eq]
    exact ofWeight_add (2, 0) τ (pos (z B)) hτwt hpos_zB_wt
  have hsmall_of_pow_mem : ∀ x : R,
      (∀ (J : Ideal R) [J.IsTwoSided], J.IsHomogeneous grading → IsOpen (J : Set R) →
        ∃ N : ℕ, x ^ N ∈ J) → IsTopologicallyNilpotent x := by
    intro x hx
    rw [IsTopologicallyNilpotent, Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨J, hJts, hJhom, hJo, hJsub⟩ := hbasis U hU
    have _ : J.IsTwoSided := hJts
    obtain ⟨N, hN⟩ := hx J hJhom hJo
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => hJsub ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    exact J.mul_mem_right (x ^ k) hN
  have sum_nilpotent_of_commuting : ∀ {B' : Type} [Ring B'] {P' : ZMod 2 → AddSubgroup B'},
      IsSuperParity P' → ∀ {ι : Type} (s : Finset ι) (v : ι → B'),
      (∀ j ∈ s, v j ∈ P' ((0 : ℤ))) → (∀ j ∈ s, IsNilpotent (v j)) →
      IsNilpotent (∑ j ∈ s, v j) := by
    intro B' _ P' hP' ι s v hv hn
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact ⟨1, by simp⟩
    | @insert a s ha ih =>
        have hva : v a ∈ P' ((0 : ℤ)) := hv a (Finset.mem_insert_self a s)
        have hvs_mem : (∑ j ∈ s, v j) ∈ P' ((0 : ℤ)) :=
          AddSubgroup.sum_mem (P' ((0 : ℤ))) fun j hj =>
            hv j (Finset.mem_insert_of_mem hj)
        have hcomm : Commute (v a) (∑ j ∈ s, v j) := by
          refine (commute_iff_eq _ _).mpr ?_
          have hsc := hP'.comm (0 : ℤ) (0 : ℤ) (v a) (∑ j ∈ s, v j) hva hvs_mem
          have h := (HodgeAtoms.QRR.superCommute_iff (0 : ℤ) (0 : ℤ) _ _).mp hsc
          simpa using h
        rw [Finset.sum_insert ha]
        exact Commute.isNilpotent_add hcomm (hn a (Finset.mem_insert_self a s))
          (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
            (fun j hj => hn j (Finset.mem_insert_of_mem hj)))
  have ht_small : small t := by
    intro n a
    by_cases hpar : signDegree a = 1
    · have hmem := ht_wt n a
      have hw : ((2 : ℤ) - (deg a : ℤ) - 2 * n, (0 : ZMod 2) - signDegree a) =
          ((2 : ℤ) - (deg a : ℤ) - 2 * n, 1) := by
        apply Prod.ext
        · rfl
        · change (0 : ZMod 2) - signDegree a = 1
          rw [hpar]
          decide
      rw [hw] at hmem
      have hsq := hodd0 ((2 : ℤ) - (deg a : ℤ) - 2 * n) (t n a) hmem
      exact IsNilpotent.isTopologicallyNilpotent ⟨2, by simpa [pow_two] using hsq⟩
    · have h0 : signDegree a = 0 := by
        rcases ZMod.eq_zero_or_eq_one (signDegree a) with h | h
        · exact h
        · exact absurd h hpar
      apply hsmall_of_pow_mem (t n a)
      intro J hJts hJhom hJo
      have _ : J.IsTwoSided := hJts
      by_cases hn : n < 0
      · have htn0 : t n a = 0 := by
          rw [ht_eq]
          change τ n a + pos (z B) n a = 0
          have hn0 : n ≠ 0 := by omega
          rw [hτzero n hn0 a]
          dsimp only [pos]
          rw [if_pos hn]
          simp
        exact ⟨1, by rw [htn0, pow_one]; exact J.zero_mem⟩
      · have ht_n : t n a = τ n a + w (n - 1) a +
            ∑' l : Index, w l.1 l.2 * second τ ((0, l.2)) (n - 1 - l.1) a := by
          rw [ht_eq]
          change τ n a + pos (z B) n a = _
          have hposn : pos (z B) n a = B (n - 1) a := by
            dsimp only [pos, z]
            rw [if_neg hn]
          have hBfun : B (n - 1) a = w (n - 1) a +
              ∑' l : Index, w l.1 l.2 * second τ ((0, l.2)) (n - 1 - l.1) a := by
            dsimp only [B, M, solutionTerm]
            rfl
          rw [hposn, hBfun]
          abel
        let f : Index → R := fun l => w l.1 l.2 *
          second τ ((0, l.2)) (n - 1 - l.1) a
        have hf_sum : Summable f := by
          simpa only [f, solutionTerm] using hQ_sum_w (n - 1) a
        have hLv_fin : {l : Index | w l.1 l.2 ∉ (J : Set R)}.Finite := by
          refine (hw_comp.1 (J : Set R) (hJo.mem_nhds J.zero_mem)).preimage
            (f := fun l : Index => ((l.1 : ℤ), l.2)) (Function.Injective.injOn ?_)
          intro x y hxy
          obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
          exact ofLex.injective (Prod.ext (Int.ofNat.inj h1) h2)
        let s : Finset Index := hLv_fin.toFinset
        have hfJ : ∀ l, l ∉ s → f l ∈ J := by
          intro l hl
          have hwl : w l.1 l.2 ∈ J := by
            by_contra hnot
            exact hl (hLv_fin.mem_toFinset.mpr hnot)
          exact Ideal.IsTwoSided.mul_mem_of_left (second τ ((0, l.2)) (n - 1 - l.1) a) hwl
        have hmodS : Ideal.Quotient.mk J (∑' l : Index, f l) =
            ∑ l ∈ s, Ideal.Quotient.mk J (f l) :=
          hasSum_mod_open hf_sum.hasSum J hJo s hfJ
        have hfl_hom (l : Index) : f l ∈ grading (2 - (deg a : ℤ) - 2 * n, (0 : ZMod 2)) := by
          have hwl_mem := hw_wt l.1 l.2
          have hsec_mem := hsτ0 l (n - 1 - l.1) a
          have hz2_neg : ∀ x : ZMod 2, -x = x := by decide
          have hwl_par : (0 : ZMod 2) - signDegree l.2 = signDegree l.2 := by
            rw [zero_sub, hz2_neg]
          have hwl_mem' : w l.1 l.2 ∈ grading ((0 : ℤ) - (deg l.2 : ℤ) - 2 * (l.1 : ℤ),
              signDegree l.2) := by
            simpa only [hwl_par] using hwl_mem
          have hsec_mem' : second τ ((0, l.2)) (n - 1 - l.1) a ∈
              grading ((deg l.2 : ℤ) - (deg a : ℤ) - 2 * (n - 1 - l.1),
                signDegree l.2) := by
            simpa only [h0, sub_zero] using hsec_mem
          have hmul := SetLike.GradedMul.mul_mem hwl_mem' hsec_mem'
          have hweight : ((0 : ℤ) - (deg l.2 : ℤ) - 2 * (l.1 : ℤ), signDegree l.2) +
              ((deg l.2 : ℤ) - (deg a : ℤ) - 2 * (n - 1 - l.1), signDegree l.2) =
              (2 - (deg a : ℤ) - 2 * n, (0 : ZMod 2)) := by
            apply Prod.ext
            · simp only [Prod.fst_add]
              ring
            · simp only [Prod.snd_add]
              have hz2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
              exact hz2_add_self (signDegree l.2)
          rw [hweight] at hmul
          exact hmul
        have hfl_nil (l : Index) : IsNilpotent (Ideal.Quotient.mk J (f l)) := by
          by_cases hlpar : signDegree l.2 = 1
          · have hwl_mem := hw_wt l.1 l.2
            have hsec_mem := hsτ0 l (n - 1 - l.1) a
            have hz2_neg : ∀ x : ZMod 2, -x = x := by decide
            have hwl_par : (0 : ZMod 2) - signDegree l.2 = 1 := by
              rw [hlpar]
              decide
            have hsec_par : signDegree l.2 - signDegree a = 1 := by
              rw [hlpar, h0]
              decide
            have hwl_odd : w l.1 l.2 ∈ grading ((0 : ℤ) - (deg l.2 : ℤ) - 2 * (l.1 : ℤ), 1) := by
              simpa only [hwl_par] using hwl_mem
            have hsec_odd : second τ ((0, l.2)) (n - 1 - l.1) a ∈
                grading ((deg l.2 : ℤ) - (deg a : ℤ) - 2 * (n - 1 - l.1), 1) := by
              simpa only [hsec_par] using hsec_mem
            have hwl2 : w l.1 l.2 * w l.1 l.2 = 0 := hodd0 _ _ hwl_odd
            have hsuper : w l.1 l.2 * second τ ((0, l.2)) (n - 1 - l.1) a =
                -(second τ ((0, l.2)) (n - 1 - l.1) a * w l.1 l.2) := by
              have h := SupercommutativeRing.supercomm hwl_odd hsec_odd
              simpa using h
            have hswap : second τ ((0, l.2)) (n - 1 - l.1) a * w l.1 l.2 =
                -(w l.1 l.2 * second τ ((0, l.2)) (n - 1 - l.1) a) := by
              rw [hsuper, neg_neg]
            have hsq : f l * f l = 0 := by
              dsimp only [f]
              calc
                (w l.1 l.2 * second τ ((0, l.2)) (n - 1 - l.1) a) *
                    (w l.1 l.2 * second τ ((0, l.2)) (n - 1 - l.1) a)
                    = w l.1 l.2 * ((second τ ((0, l.2)) (n - 1 - l.1) a) *
                        w l.1 l.2) * second τ ((0, l.2)) (n - 1 - l.1) a := by
                      simp only [mul_assoc]
                _ = w l.1 l.2 * (-(w l.1 l.2 *
                        second τ ((0, l.2)) (n - 1 - l.1) a)) *
                      second τ ((0, l.2)) (n - 1 - l.1) a := by rw [hswap]
                _ = -((w l.1 l.2 * w l.1 l.2) *
                      (second τ ((0, l.2)) (n - 1 - l.1) a *
                        second τ ((0, l.2)) (n - 1 - l.1) a)) := by
                      simp only [mul_neg, neg_mul, mul_assoc]
                _ = 0 := by rw [hwl2]; simp
            refine ⟨2, ?_⟩
            rw [← map_pow, show f l ^ 2 = 0 by simpa [pow_two] using hsq, map_zero]
          · have hl0 : signDegree l.2 = 0 := by
              rcases ZMod.eq_zero_or_eq_one (signDegree l.2) with h | h
              · exact h
              · exact absurd h hlpar
            have hwl_mem := hw_wt l.1 l.2
            have hsec_mem := hsτ0 l (n - 1 - l.1) a
            have hwl_par : (0 : ZMod 2) - signDegree l.2 = 0 := by
              rw [hl0]
              decide
            have hsec_par : signDegree l.2 - signDegree a = 0 := by
              rw [hl0, h0]
              decide
            have hwl_even : w l.1 l.2 ∈ grading ((0 : ℤ) - (deg l.2 : ℤ) - 2 * (l.1 : ℤ), 0) := by
              simpa only [hwl_par] using hwl_mem
            have hsec_even : second τ ((0, l.2)) (n - 1 - l.1) a ∈
                grading ((deg l.2 : ℤ) - (deg a : ℤ) - 2 * (n - 1 - l.1), 0) := by
              simpa only [hsec_par] using hsec_mem
            have hce := SupercommutativeRing.supercomm hwl_even hsec_even
            simp only [zero_ne_one, and_false, if_false, Prod.snd_zero] at hce
            have hcomm : Commute (w l.1 l.2)
                (second τ ((0, l.2)) (n - 1 - l.1) a) :=
              (commute_iff_eq _ _).mpr hce
            obtain ⟨N, hN⟩ : ∃ N : ℕ, (w l.1 l.2) ^ N ∈ J := by
              have htend := hw_small l.1 l.2
              unfold IsTopologicallyNilpotent at htend
              exact (htend.eventually (p := fun y => y ∈ (J : Set R))
                (hJo.mem_nhds J.zero_mem)).exists
            refine ⟨N, ?_⟩
            rw [← map_pow]
            have hfpow : (f l) ^ N = (w l.1 l.2) ^ N *
                (second τ ((0, l.2)) (n - 1 - l.1) a) ^ N := by
              dsimp only [f]
              exact hcomm.mul_pow N
            rw [hfpow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right _ hN)
        let Pquot : ZMod 2 → AddSubgroup (R ⧸ J) := fun p =>
          (⨆ m : ℤ, grading (m, p) : AddSubgroup R).map (Ideal.Quotient.mk J).toAddMonoidHom
        have hPquot : IsSuperParity Pquot := superParity_image (Ideal.Quotient.mk J)
        have hmemP : ∀ {x : R} {m : ℤ}, x ∈ grading (m, 0) →
            Ideal.Quotient.mk J x ∈ Pquot (0 : ℤ) := by
          intro x m hx
          refine AddSubgroup.mem_map.mpr ⟨x, ?_, rfl⟩
          exact AddSubgroup.mem_iSup_of_mem (S := fun m' : ℤ => grading (m', (0 : ZMod 2))) m hx
        have hτterm_hom : τ n a ∈ grading (2 - (deg a : ℤ) - 2 * n, (0 : ZMod 2)) := by
          have h := hτwt n a
          simpa only [h0, sub_zero] using h
        have hwterm_hom : w (n - 1) a ∈ grading (2 - (deg a : ℤ) - 2 * n, (0 : ZMod 2)) := by
          have h := hw_wt (n - 1) a
          have hw : ((0 : ℤ) - (deg a : ℤ) - 2 * (n - 1), (0 : ZMod 2) - signDegree a) =
              (2 - (deg a : ℤ) - 2 * n, (0 : ZMod 2)) := by
            apply Prod.ext
            · ring
            · change (0 : ZMod 2) - signDegree a = 0
              rw [h0]
              decide
          simpa only [hw] using h
        let ι := Option (Option {l : Index // l ∈ s})
        let val : ι → R ⧸ J := fun j =>
          match j with
          | none => Ideal.Quotient.mk J (τ n a)
          | some none => Ideal.Quotient.mk J (w (n - 1) a)
          | some (some l) => Ideal.Quotient.mk J (f l.val)
        have hvalP : ∀ j : ι, val j ∈ Pquot ((0 : ℤ)) := by
          intro j
          cases j with
          | none => exact hmemP hτterm_hom
          | some j =>
            cases j with
            | none => exact hmemP hwterm_hom
            | some l => exact hmemP (hfl_hom l.val)
        have hvalNil : ∀ j : ι, IsNilpotent (val j) := by
          intro j
          cases j with
          | none =>
            have htend := hτsmall n a
            have hpow : ∃ N : ℕ, (τ n a) ^ N ∈ (J : Set R) := by
              unfold IsTopologicallyNilpotent at htend
              exact (htend.eventually (p := fun y => y ∈ (J : Set R))
                (hJo.mem_nhds J.zero_mem)).exists
            obtain ⟨N, hN⟩ := hpow
            exact ⟨N, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hN]⟩
          | some j =>
            cases j with
            | none =>
              have htend := hw_small (n - 1) a
              have hpow : ∃ N : ℕ, (w (n - 1) a) ^ N ∈ (J : Set R) := by
                unfold IsTopologicallyNilpotent at htend
                exact (htend.eventually (p := fun y => y ∈ (J : Set R))
                  (hJo.mem_nhds J.zero_mem)).exists
              obtain ⟨N, hN⟩ := hpow
              exact ⟨N, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hN]⟩
            | some l => exact hfl_nil l.val
        have hmk_eq : Ideal.Quotient.mk J (t n a) = ∑ j : ι, val j := by
          rw [ht_n, map_add, map_add, hmodS]
          simp only [val, ι, Fintype.sum_option]
          rw [Finset.sum_coe_sort s (fun l : Index => Ideal.Quotient.mk J (f l))]
          abel
        have hnil_sum : IsNilpotent (∑ j : ι, val j) :=
          sum_nilpotent_of_commuting (B' := R ⧸ J) (P' := Pquot) hPquot
            (Finset.univ : Finset ι) val (fun j _ => hvalP j) (fun j _ => hvalNil j)
        have hnil : IsNilpotent (Ideal.Quotient.mk J (t n a)) := by
          rw [hmk_eq]
          exact hnil_sum
        obtain ⟨N, hN⟩ := hnil
        refine ⟨N, ?_⟩
        have hmkpow : Ideal.Quotient.mk J ((t n a) ^ N) = 0 := by
          rw [map_pow]
          exact hN
        exact Ideal.Quotient.eq_zero_iff_mem.mp hmkpow
  refine ⟨⟨ht_comp, htpos⟩, ht_wt, ht_small⟩

end HodgeAtoms.FormalRuling
