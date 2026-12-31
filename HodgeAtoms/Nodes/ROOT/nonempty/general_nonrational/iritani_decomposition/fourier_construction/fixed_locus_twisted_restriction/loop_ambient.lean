module
public import Mathlib.CategoryTheory.Triangulated.Functor

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- The two composites into a common refinement agree. Taking the ratio
of the two final maps identifies the loop with the inverse differential
of the ambient translation, also on the shifted middle map. -/
theorem bigJFixed_loop_ambient {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    (H : C ⥤ D) [H.Additive] [H.CommShift ℤ]
    {T K : C} {T' K' W V : D}
    {f : T ⟶ K} {m : T⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧}
    (hm : m = -f⟦(1 : ℤ)⟧')
    (f' : T' ⟶ K') (d : H.obj K ⟶ H.obj K) (l : H.obj K ≅ K')
    (b₀ b₁ : H.obj T ≅ T') (s : T' ≅ W) (z₀ z₁ : W ≅ V)
    (h₀ : b₀.hom ≫ f' = H.map f ≫ l.hom)
    (h₁ : b₁.hom ≫ f' = H.map f ≫ d ≫ l.hom)
    (hp : b₀.hom ≫ s.hom ≫ z₀.hom = b₁.hom ≫ s.hom ≫ z₁.hom) :
    let y := (z₀.symm ≪≫ z₁).hom
    let e := b₀ ≪≫ s ≪≫ z₀
    let j := (H.commShiftIso 1).app T ≪≫ (shiftFunctor D (1 : ℤ)).mapIso e
    let n := j.inv ≫ H.map m ≫ (H.commShiftIso 1).hom.app K
    y ≫ e.inv ≫ H.map f ≫ d = e.inv ≫ H.map f ∧
      y⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n := by
  intro y e j n
  have h : e.inv = z₁.inv ≫ s.inv ≫ b₁.inv := by
    apply (cancel_epi e.hom).mp
    rw [e.hom_inv_id]
    change _ = (b₀.hom ≫ s.hom ≫ z₀.hom) ≫ _
    rw [hp]
    simp only [Category.assoc,z₁.hom_inv_id_assoc,s.hom_inv_id_assoc,b₁.hom_inv_id]
  have eq : y ≫ e.inv ≫ H.map f ≫ d = e.inv ≫ H.map f := by
    apply (cancel_mono l.hom).mp
    simp only [Category.assoc,← h₀,← h₁]
    rw [h]
    simp only [y, Iso.symm_hom, Iso.trans_hom, Category.assoc, b₁.inv_hom_id_assoc,
      z₁.hom_inv_id_assoc]
    have ht := congrArg (fun r => r ≫ b₀.hom ≫ f') h.symm
    simpa only [e, Iso.trans_inv, Category.assoc, b₀.inv_hom_id_assoc] using ht.symm
  refine ⟨eq, ?_⟩
  have hn : n = -(e.inv ≫ H.map f)⟦(1 : ℤ)⟧' := by
    simp only [n,j,hm,Iso.trans_inv,Functor.mapIso_inv,Iso.app_inv,H.map_neg,
      Preadditive.neg_comp,Preadditive.comp_neg,Category.assoc,
      H.commShiftIso_hom_naturality,Iso.inv_hom_id_app_assoc,Functor.map_comp]
  rw [hn, Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc e.inv, eq]

end HodgeAtoms.Stack
