module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge

universe u v

namespace HodgeAtoms

/-- The direct-sum rational Hodge structure on a finite product `∀ i : ι, B i`, whose
`(p, q)` piece in `ℂ ⊗[ℚ] (∀ i, B i)` corresponds under `TensorProduct.piRight` to
`Submodule.pi Set.univ fun i => (DB i).piece (p, q)`. -/
@[blueprint "pi_rational_hodge_structure"]
def piRationalHodgeStructure
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {B : ι → Type v} [∀ i, AddCommGroup (B i)] [∀ i, Module ℚ (B i)]
    [∀ i, FiniteDimensional ℚ (B i)]
    (DB : ∀ i, RationalHodgeStructure (B i)) :
    RationalHodgeStructure (∀ i, B i) where
  piece pq :=
    (Submodule.pi Set.univ fun i => (DB i).piece pq).comap
      (TensorProduct.piRight ℚ ℂ ℂ B).toLinearMap
  isInternal := by
    let e := TensorProduct.piRight ℚ ℂ ℂ B
    have hB : ∀ i, iSupIndep (DB i).piece ∧ (⨆ pq, (DB i).piece pq) = ⊤ := fun i =>
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (DB i).piece).mp
        (DB i).isInternal
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · intro pq
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have h1 : ∀ i, e x i ∈ (DB i).piece pq := fun i => hx1 i (Set.mem_univ i)
      have h2 : e x ∈ ⨆ rs ≠ pq, Submodule.pi Set.univ fun i => (DB i).piece rs := by
        have hle : (⨆ rs ≠ pq, (Submodule.pi Set.univ fun i => (DB i).piece rs).comap e.toLinearMap).map e.toLinearMap ≤
            ⨆ rs ≠ pq, Submodule.pi Set.univ fun i => (DB i).piece rs := by
          rw [Submodule.map_iSup]
          refine iSup_le fun rs => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hrs => ?_
          exact (Submodule.map_comap_le _ _).trans
            (le_iSup₂ (f := fun rs _ => Submodule.pi Set.univ fun i => (DB i).piece rs) rs hrs)
        exact hle ⟨x, hx2, rfl⟩
      have hcomp : ∀ i, e x i = 0 := fun i => by
        refine (Submodule.disjoint_def.mp ((hB i).1 pq)) (e x i) (h1 i) ?_
        have hproj : (⨆ rs ≠ pq, Submodule.pi Set.univ fun j => (DB j).piece rs).map
            (LinearMap.proj i) ≤ ⨆ rs ≠ pq, (DB i).piece rs := by
          rw [Submodule.map_iSup]
          refine iSup_le fun rs => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hrs => ?_
          refine le_trans ?_ (le_iSup₂ (f := fun rs _ => (DB i).piece rs) rs hrs)
          rintro _ ⟨y, hy, rfl⟩
          exact hy i (Set.mem_univ i)
        exact hproj ⟨e x, h2, rfl⟩
      exact e.injective (by rw [map_zero]; exact funext hcomp)
    · rw [eq_top_iff]
      intro x _
      have hmemSingle : ∀ i, e.symm (Pi.single i (e x i)) ∈
          ⨆ pq, (Submodule.pi Set.univ fun j => (DB j).piece pq).comap e.toLinearMap := by
        intro i
        have hxi : e x i ∈ ⨆ pq, (DB i).piece pq := by rw [(hB i).2]; trivial
        refine Submodule.iSup_induction (DB i).piece
          (motive := fun b => e.symm (Pi.single i b) ∈
            ⨆ pq, (Submodule.pi Set.univ fun j => (DB j).piece pq).comap e.toLinearMap)
          hxi (fun pq b hb => ?_) (by simp) (fun b₁ b₂ hb₁ hb₂ => ?_)
        · refine Submodule.mem_iSup_of_mem pq ?_
          change ∀ j ∈ Set.univ, e (e.symm (Pi.single i b)) j ∈ (DB j).piece pq
          intro j _
          rw [e.apply_symm_apply]
          by_cases hji : j = i
          · subst hji; simpa using hb
          · simp [Pi.single_eq_of_ne hji]
        · rw [Pi.single_add, map_add]
          exact Submodule.add_mem _ hb₁ hb₂
      have hsum : x = ∑ i : ι, e.symm (Pi.single i (e x i)) := by
        rw [← map_sum]
        have : (∑ i : ι, Pi.single i (e x i)) = e x := by
          ext j
          simp [Finset.sum_apply]
        rw [this, e.symm_apply_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => hmemSingle i
  finite_support := by
    let e := TensorProduct.piRight ℚ ℂ ℂ B
    refine (Set.finite_iUnion fun i => (DB i).finite_support).subset fun pq hpq => ?_
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_ne_iff] at h
    apply hpq
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    refine e.injective ?_
    rw [map_zero]
    ext i
    have hi : e x i ∈ (DB i).piece pq := hx i (Set.mem_univ i)
    rwa [h i, Submodule.mem_bot] at hi
  conj_piece pq := by
    let e := TensorProduct.piRight ℚ ℂ ℂ B
    have hconj : ∀ x : ℂ ⊗[ℚ] (∀ i, B i),
        e ((latticeConjugation (isBaseChange_ratTensorMap ℂ (∀ i, B i))).toEquiv x) =
          fun i => (latticeConjugation (isBaseChange_ratTensorMap ℂ (B i))).toEquiv (e x i) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul c f =>
        ext i
        simp only [e, latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
          TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
      | add x y hx hy =>
        rw [map_add, map_add, map_add, hx, hy]
        ext i
        simp only [Pi.add_apply, map_add]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ∀ i ∈ Set.univ,
        e ((latticeConjugation (isBaseChange_ratTensorMap ℂ (∀ i, B i))).toEquiv x) i ∈
          (DB i).piece (pq.2, pq.1)
      intro i _
      rw [hconj x, ← (DB i).conj_piece pq]
      exact ⟨e x i, hx i (Set.mem_univ i), rfl⟩
    · intro hy
      have hcomp : ∀ i, ∃ a ∈ (DB i).piece pq,
          (latticeConjugation (isBaseChange_ratTensorMap ℂ (B i))).toEquiv a = e y i := by
        intro i
        have hyi : e y i ∈ ((DB i).piece pq).map
            (latticeConjugation (isBaseChange_ratTensorMap ℂ (B i))).toEquiv.toLinearMap := by
          rw [(DB i).conj_piece pq]
          exact hy i (Set.mem_univ i)
        rcases hyi with ⟨a, ha, haeq⟩
        exact ⟨a, ha, haeq⟩
      choose a ha haeq using hcomp
      refine ⟨e.symm a, ?_, ?_⟩
      · change ∀ i ∈ Set.univ, e (e.symm a) i ∈ (DB i).piece pq
        intro i _
        rw [e.apply_symm_apply]
        exact ha i
      · apply e.injective
        change e ((latticeConjugation (isBaseChange_ratTensorMap ℂ (∀ i, B i))).toEquiv
          (e.symm a)) = e y
        rw [hconj, e.apply_symm_apply]
        exact funext haeq

end HodgeAtoms

end
