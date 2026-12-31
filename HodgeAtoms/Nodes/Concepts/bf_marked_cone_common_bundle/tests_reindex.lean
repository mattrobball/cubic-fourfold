module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public section
set_option autoImplicit false
open CategoryTheory
namespace HodgeAtoms.Stack

variable {A C D E : Type*} [Category* A] [Category* C] [Category* D] [Category* E]

/-- The comparison of underlying objects on an equivalent category extends
to all objects with the prescribed normalization. -/
theorem markedBaseComparison (u : A ⥤ C) [u.IsEquivalence] (v : A ⥤ D)
    (B : C ⥤ E) (T : D ⥤ E) (R : C ⥤ D) (j : u ⋙ R ≅ v) (p : v ⋙ T ≅ u ⋙ B) :
    ∃ a : R ⋙ T ≅ B, ∀ x, a.hom.app (u.obj x) = T.map (j.hom.app x) ≫ p.hom.app x := by
  let F := (CategoryTheory.Functor.whiskeringLeft _ _ E).obj u
  let e : F.obj (R ⋙ T) ≅ F.obj B := CategoryTheory.Functor.isoWhiskerRight j T ≪≫ p
  refine ⟨F.preimageIso e, fun x => ?_⟩
  have h : F.map (F.preimageIso e).hom = e.hom := by simp
  exact NatTrans.congr_app h x

/-- Reindexing over corresponding points commutes with the functors to
tests over their common base. The same comparison acts on each source. -/
theorem markedTestsReindex (B : C ⥤ E) (T : D ⥤ E) (R : C ⥤ D) (a : R ⋙ T ≅ B)
    {x : C} {y : D} {U : E} (j : R.obj x ≅ y) (p : B.obj x ⟶ U) (q : T.obj y ⟶ U)
    (h : a.hom.app x ≫ p = T.map j.hom ≫ q) :
    ∃ k : (Over.post R ⋙ Over.map j.hom) ⋙ Over.post T ⋙ Over.map q ≅
        Over.post B ⋙ Over.map p,
      ∀ V : Over x, (k.hom.app V).left = a.hom.app V.left := by
  let e (V : Over x) : ((Over.post R ⋙ Over.map j.hom) ⋙ Over.post T ⋙ Over.map q).obj V ≅
      (Over.post B ⋙ Over.map p).obj V := Over.isoMk (a.app V.left) (by
    change a.hom.app V.left ≫ B.map V.hom ≫ p = T.map (R.map V.hom ≫ j.hom) ≫ q
    rw [← a.hom.naturality_assoc, h, T.map_comp, Category.assoc]
    rfl)
  refine ⟨NatIso.ofComponents e ?_, fun V => rfl⟩
  intro V V' g
  ext
  exact a.hom.naturality g.left

end HodgeAtoms.Stack
