module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import StacksFrontier.CategoryTheory.TwoFibreProduct.AsPullback
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Stacks.CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v

/-- Postcomposing both legs of a categorical pullback with an equivalence `H` induces an
equivalence of categorical pullbacks (the library functor `mapBase`). -/
theorem categoricalPullback_mapBase_isEquivalence {A B C D : Type*} [Category A] [Category B]
    [Category C] [Category D] (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D) [H.IsEquivalence] :
    (Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase F G H).IsEquivalence := by
  let E := H.asEquivalence
  let Ginv : CategoricalPullback (F ⋙ H) (G ⋙ H) ⥤ CategoricalPullback F G :=
    { obj := fun z => ⟨z.fst, z.snd,
        E.unitIso.app (F.obj z.fst) ≪≫ E.inverse.mapIso z.iso ≪≫
          (E.unitIso.app (G.obj z.snd)).symm⟩
      map := fun {X Y} k => ⟨k.fst, k.snd, by
        have hnat1 := E.unitIso.hom.naturality (F.map k.fst)
        have hnat2 := E.unitIso.inv.naturality (G.map k.snd)
        simp only [Functor.id_map] at hnat1 hnat2
        have hnat2' : E.inverse.map (H.map (G.map k.snd)) ≫
            E.unitIso.inv.app (G.obj Y.snd) =
            E.unitIso.inv.app (G.obj X.snd) ≫ G.map k.snd := hnat2
        have hw : H.map (F.map k.fst) ≫ Y.iso.hom =
            X.iso.hom ≫ H.map (G.map k.snd) := k.w
        simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.app]
        calc F.map k.fst ≫ (E.unitIso.hom.app (F.obj Y.fst) ≫ E.inverse.map Y.iso.hom ≫
                E.unitIso.inv.app (G.obj Y.snd))
            = (E.unitIso.hom.app (F.obj X.fst) ≫ E.inverse.map (H.map (F.map k.fst))) ≫
                (E.inverse.map Y.iso.hom ≫ E.unitIso.inv.app (G.obj Y.snd)) := by
              rw [← Category.assoc, ← Category.assoc, hnat1, Functor.comp_map, Category.assoc]
              rfl
          _ = E.unitIso.hom.app (F.obj X.fst) ≫
                (E.inverse.map (H.map (F.map k.fst) ≫ Y.iso.hom) ≫
                  E.unitIso.inv.app (G.obj Y.snd)) := by
              rw [Category.assoc (E.unitIso.hom.app (F.obj X.fst))
                  (E.inverse.map (H.map (F.map k.fst))) (E.inverse.map Y.iso.hom ≫
                    E.unitIso.inv.app (G.obj Y.snd)),
                ← Category.assoc (E.inverse.map (H.map (F.map k.fst)))
                  (E.inverse.map Y.iso.hom) (E.unitIso.inv.app (G.obj Y.snd)),
                ← Functor.map_comp]
          _ = E.unitIso.hom.app (F.obj X.fst) ≫
                (E.inverse.map (X.iso.hom ≫ H.map (G.map k.snd)) ≫
                  E.unitIso.inv.app (G.obj Y.snd)) := by
              rw [hw]
          _ = (E.unitIso.hom.app (F.obj X.fst) ≫ E.inverse.map X.iso.hom ≫
                E.unitIso.inv.app (G.obj X.snd)) ≫ G.map k.snd := by
              rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, Category.assoc, hnat2',
                Category.assoc]
              simp only [Category.assoc]⟩ }
  have hinv : ∀ x, inv (E.unitIso.hom.app x) = E.unitIso.inv.app x :=
    fun x => (IsIso.eq_inv_of_hom_inv_id (E.unitIso_hom_inv_id_app x)).symm
  have hGeasy : Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase F G H ⋙ Ginv ≅ 𝟭 (CategoricalPullback F G) :=
    NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      simp [Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase, Ginv, hinv]
      change z.iso.hom = E.unitIso.hom.app (F.obj z.fst) ≫
        ((H ⋙ E.inverse).map z.iso.hom ≫ E.unitIso.inv.app (G.obj z.snd))
      have hcomp : E.unitIso.hom.app (G.obj z.snd) ≫ E.unitIso.inv.app (G.obj z.snd) =
          𝟙 (G.obj z.snd) := by
        have h := congrArg (fun α => α.app (G.obj z.snd)) E.unitIso.hom_inv_id
        simpa using h
      rw [← Category.assoc]
      change z.iso.hom = (E.unitIso.hom.app (F.obj z.fst) ≫
        (E.functor ⋙ E.inverse).map z.iso.hom) ≫ E.unitIso.inv.app (G.obj z.snd)
      rw [← E.unitIso.hom.naturality z.iso.hom, Category.assoc, hcomp]
      simp))
    (fun f => by
      apply CategoricalPullback.hom_ext <;>
        dsimp only [Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase, Ginv,
          Functor.comp_map] <;> simp)
  have hGhard : Ginv ⋙ Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase F G H ≅
      𝟭 (CategoricalPullback (F ⋙ H) (G ⋙ H)) :=
    NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      simp [Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase, Ginv, Iso.app_hom, Iso.app_inv]
      have ht1 : H.map (E.unitIso.hom.app (F.obj z.fst)) =
          E.counitIso.inv.app (H.obj (F.obj z.fst)) := by
        have htri : H.map (E.unitIso.hom.app (F.obj z.fst)) ≫
            E.counitIso.hom.app (H.obj (F.obj z.fst)) =
            𝟙 (H.obj (F.obj z.fst)) :=
          E.functor_unitIso_comp (F.obj z.fst)
        apply (cancel_mono (E.counitIso.hom.app (H.obj (F.obj z.fst)))).mp
        rw [htri]
        have h2 : E.counitIso.inv.app (H.obj (F.obj z.fst)) ≫
            E.counitIso.hom.app (H.obj (F.obj z.fst)) =
            𝟙 (H.obj (F.obj z.fst)) := by
          have h := congrArg (fun α => α.app (H.obj (F.obj z.fst))) E.counitIso.inv_hom_id
          simpa using h
        exact h2.symm
      have ht2 : H.map (E.unitIso.inv.app (G.obj z.snd)) =
          E.counitIso.hom.app (H.obj (G.obj z.snd)) := by
        have htri : H.map (E.unitIso.hom.app (G.obj z.snd)) ≫
            E.counitIso.hom.app (H.obj (G.obj z.snd)) =
            𝟙 (H.obj (G.obj z.snd)) :=
          E.functor_unitIso_comp (G.obj z.snd)
        have hcomp : E.unitIso.hom.app (G.obj z.snd) ≫ E.unitIso.inv.app (G.obj z.snd) =
            𝟙 (G.obj z.snd) := by
          have h := congrArg (fun α => α.app (G.obj z.snd)) E.unitIso.hom_inv_id
          simpa using h
        apply (cancel_epi (H.map (E.unitIso.hom.app (G.obj z.snd)))).mp
        rw [← Functor.map_comp, hcomp]
        exact (Functor.map_id H (G.obj z.snd)).trans htri.symm
      have hnat := E.counitIso.inv.naturality z.iso.hom
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at hnat
      have hnat' : z.iso.hom ≫ E.counitIso.inv.app (H.obj (G.obj z.snd)) =
          E.counitIso.inv.app (H.obj (F.obj z.fst)) ≫ H.map (E.inverse.map z.iso.hom) := hnat
      have hcomp2 : E.counitIso.inv.app (H.obj (G.obj z.snd)) ≫
          E.counitIso.hom.app (H.obj (G.obj z.snd)) =
          𝟙 (H.obj (G.obj z.snd)) := by
        have h := congrArg (fun α => α.app (H.obj (G.obj z.snd))) E.counitIso.inv_hom_id
        simpa using h
      calc z.iso.hom = E.counitIso.inv.app (H.obj (F.obj z.fst)) ≫
              H.map (E.inverse.map z.iso.hom) ≫
              E.counitIso.hom.app (H.obj (G.obj z.snd)) := by
            have h1 := congrArg (· ≫ E.counitIso.hom.app (H.obj (G.obj z.snd))) hnat'
            simp only [Category.assoc, hcomp2] at h1
            exact (Category.comp_id _).symm.trans h1
        _ = H.map (E.unitIso.hom.app (F.obj z.fst)) ≫
              H.map (E.inverse.map z.iso.hom) ≫
              H.map (E.unitIso.inv.app (G.obj z.snd)) := by
            conv_rhs => rw [ht1, ht2]))
    (fun f => by
      apply CategoricalPullback.hom_ext <;>
        dsimp only [Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase, Ginv, Functor.comp_map] <;> simp)
  exact (CategoryTheory.Equivalence.symm
    (CategoryTheory.Equivalence.mk Ginv
      (Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase F G H) hGhard.symm hGeasy)).isEquivalence_functor

/-- Compatibility of `squareComparison` with postcomposing both legs by `H`: the comparison
functor of the postcomposed square is the comparison functor of the original square followed
by `mapBase`, when the 2-cells match under `H`. -/
def categoricalPullback_squareComparison_mapBase_iso {P A B C D : Type u} [Category.{v} P]
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D] (fst : P ⥤ A) (snd : P ⥤ B)
    (F : A ⥤ C) (G : B ⥤ C) (H : C ⥤ D) (cell : fst ⋙ F ≅ snd ⋙ G)
    (cell' : fst ⋙ (F ⋙ H) ≅ snd ⋙ (G ⋙ H))
    (hcell : ∀ x, cell'.hom.app x = H.map (cell.hom.app x)) :
    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison fst snd F G cell ⋙
        Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase F G H ≅
      Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison fst snd (F ⋙ H) (G ⋙ H) cell' :=
  NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      simp only [Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_obj_iso,
        Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase_obj_iso, Functor.mapIso_hom,
        Iso.app_hom, Iso.refl_hom, Functor.comp_obj,
        hcell x, Functor.map_id, Category.id_comp, Category.comp_id, Functor.comp_map]
      exact ((congrArg (· ≫ H.map (cell.hom.app x)) (Functor.map_id (F ⋙ H) _)).trans
        (Category.id_comp _)).trans
        ((Category.comp_id _).symm.trans
          (congrArg (H.map (cell.hom.app x) ≫ ·) (Functor.map_id (G ⋙ H) _).symm))))
    (fun f => by
      apply CategoricalPullback.hom_ext <;>
        simp [Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_fst,
          Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_snd,
          Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase_map_fst,
          Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase_map_snd,
          CategoricalPullback.mkIso_hom_fst, CategoricalPullback.mkIso_hom_snd] <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)

end HodgeAtoms.Stack
