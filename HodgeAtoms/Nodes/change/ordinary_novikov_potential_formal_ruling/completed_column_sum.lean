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
import Mathlib.Algebra.Group.Subgroup.Pointwise
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- Over an admissible coefficient ring, a family of completed columns of the weights of the input letters acts by summable series on each completed loop. Adding the result to the input again gives a completed loop. -/
theorem completed_column_sum
    {I : Type} [Fintype I] [LinearOrder I] {R : Type} [Ring R] [Algebra ℂ R]
    [SupercommutativeRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [T2Space R] [Module ℚ R]
    (deg : I → ℕ)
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
        let Loop := ℤ → I → R
        let signDegree (a : I) : ZMod 2 := deg a
        let ofWeight (w : ℤ × ZMod 2) (v : Loop) : Prop :=
          ∀ n a, v n a ∈ grading (w.1 - deg a - 2 * n, w.2 - signDegree a)
        let completed (v : Loop) : Prop :=
          (∀ U ∈ nhds (0 : R), {j : ℤ × I | v j.1 j.2 ∉ U}.Finite) ∧
          (∃ W : Finset (ℤ × ZMod 2), ∀ n a, v n a ∈
            ⨆ w ∈ W, grading (w.1 - deg a - 2 * n, w.2 - signDegree a))
        exact ∀ S : Index → Loop, (∀ l : Index, completed (S l) ∧
            ofWeight ((deg l.2 : ℤ) + 2 * (l.1 : ℤ), signDegree l.2) (S l)) →
          ∀ v : Loop, completed v →
            (∀ n a, Summable (fun l : Index => v l.1 l.2 * S l n a)) ∧
            completed (v + fun n a => ∑' l : Index, v l.1 l.2 * S l n a)) := by
  intro grading Index Loop signDegree ofWeight completed S hS v hv
  classical
  let _ : GradedRing grading := SupercommutativeRing.graded (A := R)
  obtain ⟨hbasis, hcomp, _, _⟩ := hadm
  have hb : ∀ U ∈ nhds (0 : R), ∃ J : Ideal R, J.IsTwoSided ∧
      IsOpen (J : Set R) ∧ (J : Set R) ⊆ U := by
    intro U hU
    obtain ⟨J, hJts, _, hJo, hJsub⟩ := hbasis U hU
    exact ⟨J, hJts, hJo, hJsub⟩
  let shift (n : ℤ) (a : I) (w : ℤ × ZMod 2) : ℤ × ZMod 2 :=
    (w.1 - (deg a : ℤ) - 2 * n, w.2 - signDegree a)
  have hshift_inj (n : ℤ) (a : I) : Function.Injective (shift n a) := by
    intro w₁ w₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [shift] at h1 h2
    ext
    · omega
    · exact sub_left_inj.mp h2
  obtain ⟨hv_fin, W, hW⟩ := hv
  have hdecomp_sum (n : ℤ) (a : I) (x : R)
      (hx : x ∈ ⨆ w ∈ W, grading (shift n a w)) :
      ∑ w ∈ W, (DirectSum.decompose grading x (shift n a w) : R) = x := by
    have h0 : ∑ w ∈ W, (DirectSum.decompose grading (0 : R) (shift n a w) : R) = 0 := by
      simp [DirectSum.decompose_zero]
    have hadd (y z : R)
        (hy : ∑ w ∈ W, (DirectSum.decompose grading y (shift n a w) : R) = y)
        (hz : ∑ w ∈ W, (DirectSum.decompose grading z (shift n a w) : R) = z) :
        ∑ w ∈ W, (DirectSum.decompose grading (y + z) (shift n a w) : R) = y + z := by
      simp only [DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add,
        Finset.sum_add_distrib, hy, hz]
    refine AddSubgroup.iSup_induction (fun w => ⨆ (_ : w ∈ W), grading (shift n a w))
      (C := fun u => ∑ w ∈ W, (DirectSum.decompose grading u (shift n a w) : R) = u)
      hx (fun w₀ y hy => ?_) h0 hadd
    refine AddSubgroup.iSup_induction (fun (_ : w₀ ∈ W) => grading (shift n a w₀))
      (C := fun u => ∑ w ∈ W, (DirectSum.decompose grading u (shift n a w) : R) = u)
      hy (fun hw₀ z hz => ?_) h0 hadd
    rw [Finset.sum_eq_single w₀]
    · exact DirectSum.decompose_of_mem_same grading hz
    · intro w _ hne
      exact DirectSum.decompose_of_mem_ne grading hz (fun heq => hne (hshift_inj n a heq).symm)
    · intro hnot
      exact False.elim (hnot hw₀)
  let emb : Index → ℤ × I := fun l => ((l.1 : ℤ), l.2)
  have hemb_inj : Function.Injective emb := by
    intro l₁ l₂ h
    dsimp only [emb] at h
    exact ofLex.injective (Prod.ext (Int.ofNat.inj (congrArg (fun p : ℤ × I => p.1) h))
      (congrArg (fun p : ℤ × I => p.2) h))
  have hv_fin_idx (U : Set R) (hU : U ∈ nhds (0 : R)) :
      {l : Index | v l.1 l.2 ∉ U}.Finite :=
    (hv_fin U hU).preimage hemb_inj.injOn
  let vw (w : ℤ × ZMod 2) (l : Index) : R :=
    (DirectSum.decompose grading (v l.1 l.2) (shift (l.1 : ℤ) l.2 w) : R)
  have hmul_mem (w : ℤ × ZMod 2) (n : ℤ) (a : I) (l : Index) :
      vw w l * S l n a ∈ grading (shift n a w) := by
    have hv_mem : vw w l ∈ grading (shift (l.1 : ℤ) l.2 w) := Subtype.coe_prop _
    have hS_mem : S l n a ∈ grading
        (((deg l.2 : ℤ) + 2 * (l.1 : ℤ)) - (deg a : ℤ) - 2 * n,
          signDegree l.2 - signDegree a) := (hS l).2 n a
    have hprod := SetLike.GradedMul.mul_mem hv_mem hS_mem
    have hdeg : shift (l.1 : ℤ) l.2 w +
        (((deg l.2 : ℤ) + 2 * (l.1 : ℤ)) - (deg a : ℤ) - 2 * n,
          signDegree l.2 - signDegree a) = shift n a w := by
      ext
      · dsimp only [shift, Prod.fst_add]
        ring
      · dsimp only [shift, Prod.snd_add]
        abel
    rwa [hdeg] at hprod
  have hpiece (w : ℤ × ZMod 2) (n : ℤ) (a : I) :
      ∃ x ∈ grading (shift n a w), HasSum (fun l : Index => vw w l * S l n a) x := by
    refine hasSum_in_complete_subgroup hb (grading (shift n a w)) (hcomp (shift n a w))
      (fun l : Index => vw w l * S l n a) (hmul_mem w n a) ?_
    intro J _ hJo
    obtain ⟨K, hKts, hKhom, hKo, hKsub⟩ := hbasis (J : Set R) (hJo.mem_nhds J.zero_mem)
    have _ : K.IsTwoSided := hKts
    refine (hv_fin_idx (K : Set R) (hKo.mem_nhds K.zero_mem)).subset ?_
    intro l hl hmemK
    apply hl
    apply hKsub
    have hcompK : vw w l ∈ K :=
      (Ideal.IsHomogeneous.mem_iff grading hKhom).mp hmemK (shift (l.1 : ℤ) l.2 w)
    exact Ideal.IsTwoSided.mul_mem_of_left (S l n a) hcompK
  choose xw hxw_mem hxw_sum using hpiece
  have htotal (n : ℤ) (a : I) :
      HasSum (fun l : Index => v l.1 l.2 * S l n a) (∑ w ∈ W, xw w n a) := by
    have hsum := hasSum_sum (s := W) (fun w _ => hxw_sum w n a)
    have hfun : (fun l : Index => ∑ w ∈ W, vw w l * S l n a) =
        (fun l : Index => v l.1 l.2 * S l n a) := by
      funext l
      rw [← Finset.sum_mul, hdecomp_sum (l.1 : ℤ) l.2 (v l.1 l.2) (hW l.1 l.2)]
    rwa [hfun] at hsum
  refine ⟨fun n a => (htotal n a).summable, ?_, ?_⟩
  · intro U hU
    obtain ⟨J, hJts, _, hJo, hJsub⟩ := hbasis U hU
    have _ : J.IsTwoSided := hJts
    have hJnhds : (J : Set R) ∈ nhds (0 : R) := hJo.mem_nhds J.zero_mem
    have hAv : {j : ℤ × I | v j.1 j.2 ∉ (J : Set R)}.Finite := hv_fin (J : Set R) hJnhds
    have hLv : {l : Index | v l.1 l.2 ∉ (J : Set R)}.Finite := hv_fin_idx (J : Set R) hJnhds
    let s : Finset Index := hLv.toFinset
    have hE : ({j : ℤ × I | v j.1 j.2 ∉ (J : Set R)} ∪
        ⋃ l ∈ (s : Set Index), {j : ℤ × I | S l j.1 j.2 ∉ (J : Set R)}).Finite :=
      hAv.union (s.finite_toSet.biUnion fun l _ => (hS l).1.1 (J : Set R) hJnhds)
    refine hE.subset ?_
    intro j hj
    by_contra hnotE
    apply hj
    apply hJsub
    have hvj : v j.1 j.2 ∈ J := by
      by_contra hnv
      exact hnotE (Or.inl hnv)
    have hSj : ∀ l ∈ s, S l j.1 j.2 ∈ J := by
      intro l hl
      by_contra hnS
      exact hnotE (Or.inr (Set.mem_biUnion hl hnS))
    have hmod : Ideal.Quotient.mk J (∑' l : Index, v l.1 l.2 * S l j.1 j.2) =
        ∑ l ∈ s, Ideal.Quotient.mk J (v l.1 l.2 * S l j.1 j.2) := by
      refine hasSum_mod_open (htotal j.1 j.2).summable.hasSum J hJo s ?_
      intro l hl
      have hvl : v l.1 l.2 ∈ J := by
        by_contra hnv
        exact hl (hLv.mem_toFinset.mpr hnv)
      exact Ideal.IsTwoSided.mul_mem_of_left (S l j.1 j.2) hvl
    have htsum_mem : (∑' l : Index, v l.1 l.2 * S l j.1 j.2) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [hmod]
      refine Finset.sum_eq_zero fun l hl => ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_left (v l.1 l.2) (hSj l hl))
    exact J.add_mem hvj htsum_mem
  · refine ⟨W, fun n a => ?_⟩
    show v n a + ∑' l : Index, v l.1 l.2 * S l n a ∈
      ⨆ w ∈ W, grading (w.1 - (deg a : ℤ) - 2 * n, w.2 - signDegree a)
    refine add_mem (hW n a) ?_
    rw [(htotal n a).tsum_eq]
    refine AddSubgroup.sum_mem _ fun w hw => ?_
    exact AddSubgroup.mem_iSup_of_mem w
      (AddSubgroup.mem_iSup_of_mem (S := fun _ : w ∈ W => grading (shift n a w)) hw (hxw_mem w n a))

end HodgeAtoms.FormalRuling
