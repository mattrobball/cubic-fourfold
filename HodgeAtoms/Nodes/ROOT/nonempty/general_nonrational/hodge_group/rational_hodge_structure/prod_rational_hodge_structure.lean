module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge

universe u v

namespace HodgeAtoms

/-- The direct-sum rational Hodge structure on `A × B`, whose `(p, q)` piece in
`ℂ ⊗[ℚ] (A × B)` corresponds under `TensorProduct.prodRight` to
`(DA.piece (p, q)).prod (DB.piece (p, q))`. -/
@[blueprint "prod_rational_hodge_structure"]
def prodRationalHodgeStructure
    {A : Type u} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    {B : Type v} [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    (DA : RationalHodgeStructure A) (DB : RationalHodgeStructure B) :
    RationalHodgeStructure (A × B) where
  piece pq :=
    ((DA.piece pq).prod (DB.piece pq)).comap
      (TensorProduct.prodRight ℚ ℂ ℂ A B).toLinearMap
  isInternal := by
    let e := TensorProduct.prodRight ℚ ℂ ℂ A B
    have hA :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top DA.piece).mp DA.isInternal
    have hB :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top DB.piece).mp DB.isInternal
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · intro pq
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have h1 : e x ∈ (DA.piece pq).prod (DB.piece pq) := hx1
      have h2 : e x ∈ ⨆ rs ≠ pq, (DA.piece rs).prod (DB.piece rs) := by
        have hle : (⨆ rs ≠ pq, ((DA.piece rs).prod (DB.piece rs)).comap e.toLinearMap).map e.toLinearMap ≤
            ⨆ rs ≠ pq, (DA.piece rs).prod (DB.piece rs) := by
          rw [Submodule.map_iSup]
          refine iSup_le fun rs => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hrs => ?_
          exact (Submodule.map_comap_le _ _).trans
            (le_iSup₂ (f := fun rs _ => (DA.piece rs).prod (DB.piece rs)) rs hrs)
        exact hle ⟨x, hx2, rfl⟩
      have hfst : (e x).1 = 0 := by
        refine (Submodule.disjoint_def.mp (hA.1 pq)) (e x).1 h1.1 ?_
        have hproj : (⨆ rs ≠ pq, (DA.piece rs).prod (DB.piece rs)).map (LinearMap.fst ℂ _ _) ≤
            ⨆ rs ≠ pq, DA.piece rs := by
          rw [Submodule.map_iSup]
          refine iSup_le fun rs => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hrs => ?_
          refine le_trans ?_ (le_iSup₂ (f := fun rs _ => DA.piece rs) rs hrs)
          rintro _ ⟨y, hy, rfl⟩
          exact hy.1
        exact hproj ⟨e x, h2, rfl⟩
      have hsnd : (e x).2 = 0 := by
        refine (Submodule.disjoint_def.mp (hB.1 pq)) (e x).2 h1.2 ?_
        have hproj : (⨆ rs ≠ pq, (DA.piece rs).prod (DB.piece rs)).map (LinearMap.snd ℂ _ _) ≤
            ⨆ rs ≠ pq, DB.piece rs := by
          rw [Submodule.map_iSup]
          refine iSup_le fun rs => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hrs => ?_
          refine le_trans ?_ (le_iSup₂ (f := fun rs _ => DB.piece rs) rs hrs)
          rintro _ ⟨y, hy, rfl⟩
          exact hy.2
        exact hproj ⟨e x, h2, rfl⟩
      exact e.injective (by rw [map_zero]; exact Prod.ext hfst hsnd)
    · rw [eq_top_iff]
      intro x _
      have hx1 : (e x).1 ∈ ⨆ pq, DA.piece pq := by rw [hA.2]; trivial
      have hx2 : (e x).2 ∈ ⨆ pq, DB.piece pq := by rw [hB.2]; trivial
      have hmem1 : e.symm ((e x).1, 0) ∈ ⨆ pq, ((DA.piece pq).prod (DB.piece pq)).comap e.toLinearMap := by
        refine Submodule.iSup_induction DA.piece
          (motive := fun a => e.symm (a, 0) ∈ ⨆ pq, ((DA.piece pq).prod (DB.piece pq)).comap e.toLinearMap)
          hx1 (fun pq a ha => ?_) (by change e.symm 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _)
          (fun a₁ a₂ ha₁ ha₂ => ?_)
        · refine Submodule.mem_iSup_of_mem pq ?_
          change e (e.symm (a, 0)) ∈ (DA.piece pq).prod (DB.piece pq)
          rw [e.apply_symm_apply]
          exact ⟨ha, Submodule.zero_mem _⟩
        · have : (a₁ + a₂, (0 : ℂ ⊗[ℚ] B)) = (a₁, 0) + (a₂, 0) := by simp
          rw [this, map_add]
          exact Submodule.add_mem _ ha₁ ha₂
      have hmem2 : e.symm (0, (e x).2) ∈ ⨆ pq, ((DA.piece pq).prod (DB.piece pq)).comap e.toLinearMap := by
        refine Submodule.iSup_induction DB.piece
          (motive := fun b => e.symm (0, b) ∈ ⨆ pq, ((DA.piece pq).prod (DB.piece pq)).comap e.toLinearMap)
          hx2 (fun pq b hb => ?_) (by change e.symm 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _)
          (fun b₁ b₂ hb₁ hb₂ => ?_)
        · refine Submodule.mem_iSup_of_mem pq ?_
          change e (e.symm (0, b)) ∈ (DA.piece pq).prod (DB.piece pq)
          rw [e.apply_symm_apply]
          exact ⟨Submodule.zero_mem _, hb⟩
        · have : ((0 : ℂ ⊗[ℚ] A), b₁ + b₂) = (0, b₁) + (0, b₂) := by simp
          rw [this, map_add]
          exact Submodule.add_mem _ hb₁ hb₂
      have hsum : x = e.symm ((e x).1, 0) + e.symm (0, (e x).2) := by
        rw [← map_add]
        have : ((e x).1, (0 : ℂ ⊗[ℚ] B)) + (0, (e x).2) = e x := by ext <;> simp
        rw [this, e.symm_apply_apply]
      rw [hsum]
      exact Submodule.add_mem _ hmem1 hmem2
  finite_support := by
    let e := TensorProduct.prodRight ℚ ℂ ℂ A B
    refine (DA.finite_support.union DB.finite_support).subset fun pq hpq => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at h
    apply hpq
    rw [eq_bot_iff]
    intro x hx
    have h1 : (e x).1 = 0 := by
      have : (e x).1 ∈ DA.piece pq := hx.1
      rwa [h.1, Submodule.mem_bot] at this
    have h2 : (e x).2 = 0 := by
      have : (e x).2 ∈ DB.piece pq := hx.2
      rwa [h.2, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact e.injective (by rw [map_zero]; exact Prod.ext h1 h2)
  conj_piece pq := by
    let e := TensorProduct.prodRight ℚ ℂ ℂ A B
    have hconj : ∀ x : ℂ ⊗[ℚ] (A × B),
        e ((latticeConjugation (isBaseChange_ratTensorMap ℂ (A × B))).toEquiv x) =
          ((latticeConjugation (isBaseChange_ratTensorMap ℂ A)).toEquiv (e x).1,
           (latticeConjugation (isBaseChange_ratTensorMap ℂ B)).toEquiv (e x).2) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul c ab =>
        rcases ab with ⟨a, b⟩
        simp only [e, latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
          TensorProduct.prodRight_tmul]
      | add x y hx hy =>
        rw [map_add, map_add, map_add, hx, hy]
        simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e ((latticeConjugation (isBaseChange_ratTensorMap ℂ (A × B))).toEquiv x) ∈
        (DA.piece (pq.2, pq.1)).prod (DB.piece (pq.2, pq.1))
      rw [hconj x]
      refine ⟨?_, ?_⟩
      · rw [← DA.conj_piece pq]
        exact ⟨(e x).1, hx.1, rfl⟩
      · rw [← DB.conj_piece pq]
        exact ⟨(e x).2, hx.2, rfl⟩
    · intro hy
      have hy1 : (e y).1 ∈ (DA.piece pq).map
          (latticeConjugation (isBaseChange_ratTensorMap ℂ A)).toEquiv.toLinearMap := by
        rw [DA.conj_piece pq]; exact hy.1
      have hy2 : (e y).2 ∈ (DB.piece pq).map
          (latticeConjugation (isBaseChange_ratTensorMap ℂ B)).toEquiv.toLinearMap := by
        rw [DB.conj_piece pq]; exact hy.2
      rcases hy1 with ⟨a, ha, haeq⟩
      rcases hy2 with ⟨b, hb, hbeq⟩
      refine ⟨e.symm (a, b), ?_, ?_⟩
      · change e (e.symm (a, b)) ∈ (DA.piece pq).prod (DB.piece pq)
        rw [e.apply_symm_apply]
        exact ⟨ha, hb⟩
      · apply e.injective
        change e ((latticeConjugation (isBaseChange_ratTensorMap ℂ (A × B))).toEquiv
          (e.symm (a, b))) = e y
        rw [hconj, e.apply_symm_apply]
        exact Prod.ext haeq hbeq

end HodgeAtoms

end
