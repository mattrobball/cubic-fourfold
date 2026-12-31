module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid.Basic
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonCube
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonProjections

public section
open CategoryTheory Limits
namespace HodgeAtoms.Stack

/-- Pullback along the second leg alone gives a cartesian first projection. -/
theorem categoricalPullback_cubeFirst
    {M₁ M₂ C₁ C₂ B₁ B₂ : Type 1}
    [Category.{0} M₁] [Category.{0} M₂] [Category.{0} C₁] [Category.{0} C₂]
    [Category.{0} B₁] [Category.{0} B₂]
    [IsGroupoid M₁] [IsGroupoid M₂] [IsGroupoid C₁] [IsGroupoid C₂]
    [IsGroupoid B₁] [IsGroupoid B₂]
    (p₁ : M₁ ⥤ B₁) (q₁ : C₁ ⥤ B₁) (p₂ : M₂ ⥤ B₂) (q₂ : C₂ ⥤ B₂)
    (m : M₂ ⥤ M₁) (c : C₂ ⥤ C₁) (b : B₂ ⥤ B₁)
    (e : m ⋙ p₁ ≅ p₂ ⋙ b) (d : c ⋙ q₁ ≅ q₂ ⋙ b)
    (L : CategoricalPullback p₂ q₂ ⥤ CategoricalPullback p₁ q₁)
    (a : L ⋙ CategoricalPullback.π₁ p₁ q₁ ≅ CategoricalPullback.π₁ p₂ q₂ ⋙ m)
    (r : L ⋙ CategoricalPullback.π₂ p₁ q₁ ≅ CategoricalPullback.π₂ p₂ q₂ ⋙ c)
    (cube : ∀ x, p₁.map (a.hom.app x) ≫ e.hom.app x.fst ≫ b.map x.iso.hom =
        (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) ≫ d.hom.app x.snd)
    (hc : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback q₁ b C₂).obj
      ⟨c, q₂, d⟩).IsEquivalence) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (CategoricalPullback.π₁ p₁ q₁) m (CategoricalPullback p₂ q₂)).obj
      ⟨L, CategoricalPullback.π₁ p₂ q₂, a⟩).IsEquivalence := by
  haveI hc' : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      c q₂ q₁ b d).IsEquivalence := hc
  haveI hcan₂swap : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₁ p₂ q₂) q₂ p₂
      (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂)
        p₂ q₂).symm).IsEquivalence := by
    exact ({ functor := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₁ p₂ q₂) q₂ p₂
                (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂).symm
             inverse := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₂ p₂) (CategoricalPullback.π₁ q₂ p₂) p₂ q₂
                (CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂) q₂ p₂).symm
             unitIso := NatIso.ofComponents
                (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
                  have hy : ((CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂)
                        q₂ p₂).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₁ p₂ q₂) q₂ p₂
                        (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂)
                          p₂ q₂).symm).obj x)).hom = x.iso.hom := by
                    rfl
                  exact ((congrArg (fun t => p₂.map (𝟙 x.fst) ≫ t) hy).trans
                    ((congrArg (· ≫ x.iso.hom) (CategoryTheory.Functor.map_id p₂ _)).trans
                      (Category.id_comp _))).trans
                    ((Category.comp_id _).symm.trans
                      (congrArg (fun t => x.iso.hom ≫ t) (CategoryTheory.Functor.map_id q₂ _).symm))))
                (fun f => by
                  refine CategoricalPullback.hom_ext ?_ ?_ <;> simp only [CategoricalPullback.mkIso,
                    Iso.refl_hom, NatTrans.id_app, Functor.id_map,
                    CategoryTheory.Limits.CategoricalPullback.comp_fst,
                    CategoryTheory.Limits.CategoricalPullback.comp_snd,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_fst,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_snd,
                    CategoryTheory.Limits.CategoricalPullback.π₁_map,
                    CategoryTheory.Limits.CategoricalPullback.π₂_map]
                  all_goals exact (Category.comp_id _).trans (Category.id_comp _).symm)
             counitIso := NatIso.ofComponents
                (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
                  have hy : x.iso.hom = ((CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂)
                        (CategoricalPullback.π₂ p₂ q₂) p₂ q₂).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₂ p₂) (CategoricalPullback.π₁ q₂ p₂) p₂ q₂
                        (CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂)
                          q₂ p₂).symm).obj x)).hom := by
                    rfl
                  have s1 : q₂.map (𝟙 x.fst) ≫ x.iso.hom =
                      q₂.map (𝟙 x.fst) ≫ ((CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂)
                        (CategoricalPullback.π₂ p₂ q₂) p₂ q₂).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₂ p₂) (CategoricalPullback.π₁ q₂ p₂) p₂ q₂
                        (CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂)
                          q₂ p₂).symm).obj x)).hom :=
                    congrArg (fun t => q₂.map (𝟙 x.fst) ≫ t) hy
                  have s2 : q₂.map (𝟙 x.fst) ≫ ((CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂)
                        (CategoricalPullback.π₂ p₂ q₂) p₂ q₂).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₂ p₂) (CategoricalPullback.π₁ q₂ p₂) p₂ q₂
                        (CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂)
                          q₂ p₂).symm).obj x)).hom =
                      ((CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂)
                        (CategoricalPullback.π₂ p₂ q₂) p₂ q₂).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₂ p₂) (CategoricalPullback.π₁ q₂ p₂) p₂ q₂
                        (CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂)
                          q₂ p₂).symm).obj x)).hom :=
                    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id q₂ _)).trans (Category.id_comp _)
                  have s3 : ((CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂)
                        (CategoricalPullback.π₂ p₂ q₂) p₂ q₂).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₂ p₂) (CategoricalPullback.π₁ q₂ p₂) p₂ q₂
                        (CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂)
                          q₂ p₂).symm).obj x)).hom =
                      ((CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂)
                        (CategoricalPullback.π₂ p₂ q₂) p₂ q₂).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₂ p₂) (CategoricalPullback.π₁ q₂ p₂) p₂ q₂
                        (CatCommSq.iso (CategoricalPullback.π₁ q₂ p₂) (CategoricalPullback.π₂ q₂ p₂)
                          q₂ p₂).symm).obj x)).hom ≫ p₂.map (𝟙 x.snd) :=
                    (Category.comp_id _).symm.trans
                      (congrArg _ (CategoryTheory.Functor.map_id p₂ _).symm)
                  exact s1.trans (s2.trans s3)))
                (fun f => by
                  refine CategoricalPullback.hom_ext ?_ ?_ <;> simp only [CategoricalPullback.mkIso,
                    Iso.refl_hom, NatTrans.id_app, Functor.id_map,
                    CategoryTheory.Limits.CategoricalPullback.comp_fst,
                    CategoryTheory.Limits.CategoricalPullback.comp_snd,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_fst,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_snd,
                    CategoryTheory.Limits.CategoricalPullback.π₁_map,
                    CategoryTheory.Limits.CategoricalPullback.π₂_map]
                  all_goals exact (Category.comp_id _).trans (Category.id_comp _).symm)
             functor_unitIso_comp := fun x => by
                refine CategoricalPullback.hom_ext ?_ ?_ <;>
                  simp only [CategoricalPullback.mkIso, Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id,
                    CategoryTheory.Limits.CategoricalPullback.comp_fst,
                    CategoryTheory.Limits.CategoricalPullback.comp_snd,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_fst,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_snd,
                    CategoryTheory.Limits.CategoricalPullback.π₁_map,
                    CategoryTheory.Limits.CategoricalPullback.π₂_map]
                all_goals exact Category.id_comp _ } :
            CategoricalPullback p₂ q₂ ≌ CategoricalPullback q₂ p₂).isEquivalence_functor
  haveI hcan₁swap : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (CategoricalPullback.π₂ p₁ q₁) (CategoricalPullback.π₁ p₁ q₁) q₁ p₁
      (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
        p₁ q₁).symm).IsEquivalence := by
    exact ({ functor := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ p₁ q₁) (CategoricalPullback.π₁ p₁ q₁) q₁ p₁
                (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁) p₁ q₁).symm
             inverse := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₁ p₁) (CategoricalPullback.π₁ q₁ p₁) p₁ q₁
                (CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁) q₁ p₁).symm
             unitIso := NatIso.ofComponents
                (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
                  have hy : ((CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁)
                        q₁ p₁).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ p₁ q₁) (CategoricalPullback.π₁ p₁ q₁) q₁ p₁
                        (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
                          p₁ q₁).symm).obj x)).hom = x.iso.hom := by
                    rfl
                  exact ((congrArg (fun t => p₁.map (𝟙 x.fst) ≫ t) hy).trans
                    ((congrArg (· ≫ x.iso.hom) (CategoryTheory.Functor.map_id p₁ _)).trans
                      (Category.id_comp _))).trans
                    ((Category.comp_id _).symm.trans
                      (congrArg (fun t => x.iso.hom ≫ t) (CategoryTheory.Functor.map_id q₁ _).symm))))
                (fun f => by
                  refine CategoricalPullback.hom_ext ?_ ?_ <;> simp only [CategoricalPullback.mkIso,
                    Iso.refl_hom, NatTrans.id_app, Functor.id_map,
                    CategoryTheory.Limits.CategoricalPullback.comp_fst,
                    CategoryTheory.Limits.CategoricalPullback.comp_snd,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_fst,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_snd,
                    CategoryTheory.Limits.CategoricalPullback.π₁_map,
                    CategoryTheory.Limits.CategoricalPullback.π₂_map]
                  all_goals exact (Category.comp_id _).trans (Category.id_comp _).symm)
             counitIso := NatIso.ofComponents
                (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
                  have hy : x.iso.hom = ((CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁)
                        (CategoricalPullback.π₂ p₁ q₁) p₁ q₁).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₁ p₁) (CategoricalPullback.π₁ q₁ p₁) p₁ q₁
                        (CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁)
                          q₁ p₁).symm).obj x)).hom := by
                    rfl
                  have s1 : q₁.map (𝟙 x.fst) ≫ x.iso.hom =
                      q₁.map (𝟙 x.fst) ≫ ((CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁)
                        (CategoricalPullback.π₂ p₁ q₁) p₁ q₁).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₁ p₁) (CategoricalPullback.π₁ q₁ p₁) p₁ q₁
                        (CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁)
                          q₁ p₁).symm).obj x)).hom :=
                    congrArg (fun t => q₁.map (𝟙 x.fst) ≫ t) hy
                  have s2 : q₁.map (𝟙 x.fst) ≫ ((CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁)
                        (CategoricalPullback.π₂ p₁ q₁) p₁ q₁).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₁ p₁) (CategoricalPullback.π₁ q₁ p₁) p₁ q₁
                        (CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁)
                          q₁ p₁).symm).obj x)).hom =
                      ((CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁)
                        (CategoricalPullback.π₂ p₁ q₁) p₁ q₁).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₁ p₁) (CategoricalPullback.π₁ q₁ p₁) p₁ q₁
                        (CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁)
                          q₁ p₁).symm).obj x)).hom :=
                    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id q₁ _)).trans (Category.id_comp _)
                  have s3 : ((CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁)
                        (CategoricalPullback.π₂ p₁ q₁) p₁ q₁).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₁ p₁) (CategoricalPullback.π₁ q₁ p₁) p₁ q₁
                        (CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁)
                          q₁ p₁).symm).obj x)).hom =
                      ((CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁)
                        (CategoricalPullback.π₂ p₁ q₁) p₁ q₁).symm.app
                      ((Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (CategoricalPullback.π₂ q₁ p₁) (CategoricalPullback.π₁ q₁ p₁) p₁ q₁
                        (CatCommSq.iso (CategoricalPullback.π₁ q₁ p₁) (CategoricalPullback.π₂ q₁ p₁)
                          q₁ p₁).symm).obj x)).hom ≫ p₁.map (𝟙 x.snd) :=
                    (Category.comp_id _).symm.trans
                      (congrArg _ (CategoryTheory.Functor.map_id p₁ _).symm)
                  exact s1.trans (s2.trans s3)))
                (fun f => by
                  refine CategoricalPullback.hom_ext ?_ ?_ <;> simp only [CategoricalPullback.mkIso,
                    Iso.refl_hom, NatTrans.id_app, Functor.id_map,
                    CategoryTheory.Limits.CategoricalPullback.comp_fst,
                    CategoryTheory.Limits.CategoricalPullback.comp_snd,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_fst,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_snd,
                    CategoryTheory.Limits.CategoricalPullback.π₁_map,
                    CategoryTheory.Limits.CategoricalPullback.π₂_map]
                  all_goals exact (Category.comp_id _).trans (Category.id_comp _).symm)
             functor_unitIso_comp := fun x => by
                refine CategoricalPullback.hom_ext ?_ ?_ <;>
                  simp only [CategoricalPullback.mkIso, Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id,
                    CategoryTheory.Limits.CategoricalPullback.comp_fst,
                    CategoryTheory.Limits.CategoricalPullback.comp_snd,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_fst,
                    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_map_snd,
                    CategoryTheory.Limits.CategoricalPullback.π₁_map,
                    CategoryTheory.Limits.CategoricalPullback.π₂_map]
                all_goals exact Category.id_comp _ } :
            CategoricalPullback p₁ q₁ ≌ CategoricalPullback q₁ p₁).isEquivalence_functor
  -- First projection.
  have hO₂' : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (CategoricalPullback.π₂ p₂ q₂ ⋙ c) (CategoricalPullback.π₁ p₂ q₂) q₁ (p₂ ⋙ b)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
        (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₁ p₂ q₂) q₂ p₂
        (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂)
          p₂ q₂).symm
        c q₁ b d)).IsEquivalence :=
    (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
      (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₁ p₂ q₂) q₂ p₂
      (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂)
        p₂ q₂).symm
      c q₁ b d).mpr hcan₂swap
  have hO₁' : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (L ⋙ CategoricalPullback.π₂ p₁ q₁) (CategoricalPullback.π₁ p₂ q₂) q₁ (m ⋙ p₁)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
        L (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₁ p₁ q₁) m a
        (CategoricalPullback.π₂ p₁ q₁) q₁ p₁
        (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
          p₁ q₁).symm)).IsEquivalence :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.isEquivalence_of_cube
      ⟨CategoricalPullback.π₂ p₂ q₂ ⋙ c, CategoricalPullback.π₁ p₂ q₂,
        Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
          (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₁ p₂ q₂) q₂ p₂
          (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂)
            p₂ q₂).symm
          c q₁ b d⟩
      ⟨L ⋙ CategoricalPullback.π₂ p₁ q₁, CategoricalPullback.π₁ p₂ q₂,
        Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
          L (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₁ p₁ q₁) m a
          (CategoricalPullback.π₂ p₁ q₁) q₁ p₁
          (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
            p₁ q₁).symm⟩
      (𝟭 _) (𝟭 _) (𝟭 _) (𝟭 _) r.symm (Iso.refl _) (Iso.refl _) e.symm
      (by
        intro x
        simp only [Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller_hom_app,
        CategoryTheory.Limits.CategoricalPullback.catCommSq_iso_hom_app,
        CategoryTheory.Limits.CategoricalPullback.catCommSq_iso_inv_app,
        Functor.id_obj, Functor.id_map, Iso.refl_hom, Iso.symm_hom, NatTrans.id_app,
        Functor.comp_obj, Functor.comp_map, Category.id_comp, Category.assoc]
        show d.hom.app x.snd ≫ b.map x.iso.inv ≫ e.inv.app x.fst ≫ p₁.map (m.map (𝟙 x.fst)) =
          q₁.map (r.inv.app x) ≫ (L.obj x).iso.inv ≫ p₁.map (a.hom.app x)
        have htail : d.hom.app x.snd ≫ b.map x.iso.inv ≫ e.inv.app x.fst ≫
              p₁.map (m.map (𝟙 x.fst)) =
            d.hom.app x.snd ≫ b.map x.iso.inv ≫ e.inv.app x.fst :=
          (congrArg (fun t => d.hom.app x.snd ≫ b.map x.iso.inv ≫ e.inv.app x.fst ≫ t)
            ((congrArg p₁.map (CategoryTheory.Functor.map_id m _)).trans (CategoryTheory.Functor.map_id p₁ _))).trans
            (congrArg (fun t => d.hom.app x.snd ≫ t)
              ((Category.assoc (b.map x.iso.inv) (e.inv.app x.fst) (𝟙 _)).symm.trans
                (Category.comp_id _)))
        have hclean : d.hom.app x.snd ≫ b.map x.iso.inv ≫ e.inv.app x.fst =
            q₁.map (r.inv.app x) ≫ (L.obj x).iso.inv ≫ p₁.map (a.hom.app x) := by
          refine (cancel_epi ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x))).1 ?_
          have h1 : ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x)) ≫
                (d.hom.app x.snd ≫ b.map x.iso.inv ≫ e.inv.app x.fst) =
              (L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫ (d.hom.app x.snd ≫
                b.map x.iso.inv ≫ e.inv.app x.fst)) :=
            Category.assoc ((L.obj x).iso.hom) (q₁.map (r.hom.app x))
              (d.hom.app x.snd ≫ b.map x.iso.inv ≫ e.inv.app x.fst)
          have h2 : (L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫ (d.hom.app x.snd ≫
                b.map x.iso.inv ≫ e.inv.app x.fst)) =
              (L.obj x).iso.hom ≫ ((q₁.map (r.hom.app x) ≫ d.hom.app x.snd) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst)) :=
            congrArg (fun t => (L.obj x).iso.hom ≫ t)
              (Category.assoc (q₁.map (r.hom.app x)) (d.hom.app x.snd)
                (b.map x.iso.inv ≫ e.inv.app x.fst)).symm
          have h3 : (L.obj x).iso.hom ≫ ((q₁.map (r.hom.app x) ≫ d.hom.app x.snd) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst)) =
              ((L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫ d.hom.app x.snd)) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst) :=
            (Category.assoc ((L.obj x).iso.hom) (q₁.map (r.hom.app x) ≫ d.hom.app x.snd)
              (b.map x.iso.inv ≫ e.inv.app x.fst)).symm
          have h4 : ((L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫ d.hom.app x.snd)) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst) =
              (p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ b.map x.iso.hom)) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst) :=
            congrArg (· ≫ (b.map x.iso.inv ≫ e.inv.app x.fst)) (cube x).symm
          have h5 : (p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ b.map x.iso.hom)) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst) =
              p₁.map (a.hom.app x) ≫ ((e.hom.app x.fst ≫ b.map x.iso.hom) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst)) :=
            Category.assoc (p₁.map (a.hom.app x)) (e.hom.app x.fst ≫ b.map x.iso.hom)
              (b.map x.iso.inv ≫ e.inv.app x.fst)
          have h6 : p₁.map (a.hom.app x) ≫ ((e.hom.app x.fst ≫ b.map x.iso.hom) ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst)) =
              p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ (b.map x.iso.hom ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst))) :=
            congrArg (fun t => p₁.map (a.hom.app x) ≫ t)
              (Category.assoc (e.hom.app x.fst) (b.map x.iso.hom)
                (b.map x.iso.inv ≫ e.inv.app x.fst))
          have h7 : p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ (b.map x.iso.hom ≫
                (b.map x.iso.inv ≫ e.inv.app x.fst))) =
              p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫
                ((b.map x.iso.hom ≫ b.map x.iso.inv) ≫ e.inv.app x.fst)) :=
            congrArg (fun t => p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ t))
              (Category.assoc (b.map x.iso.hom) (b.map x.iso.inv) (e.inv.app x.fst)).symm
          have h8 : p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫
                ((b.map x.iso.hom ≫ b.map x.iso.inv) ≫ e.inv.app x.fst)) =
              p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ e.inv.app x.fst) := by
            have hmap : b.map x.iso.hom ≫ b.map x.iso.inv = 𝟙 _ :=
              ((Functor.map_comp b x.iso.hom x.iso.inv).symm).trans
                ((congrArg b.map (Iso.hom_inv_id x.iso)).trans
                  (CategoryTheory.Functor.map_id b _))
            exact congrArg (fun t => p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ t))
              ((congrArg (· ≫ e.inv.app x.fst) hmap).trans (Category.id_comp _))
          have h9 : p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ e.inv.app x.fst) =
              p₁.map (a.hom.app x) :=
            (congrArg (fun t => p₁.map (a.hom.app x) ≫ t)
              (Iso.hom_inv_id_app e x.fst)).trans (Category.comp_id _)
          have h10 : p₁.map (a.hom.app x) =
              ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x)) ≫
                (q₁.map (r.inv.app x) ≫ (L.obj x).iso.inv ≫ p₁.map (a.hom.app x)) := by
            have hmap : q₁.map (r.hom.app x) ≫ q₁.map (r.inv.app x) = 𝟙 _ :=
              ((Functor.map_comp q₁ (r.hom.app x) (r.inv.app x)).symm).trans
                ((congrArg q₁.map (Iso.hom_inv_id_app r x)).trans (CategoryTheory.Functor.map_id q₁ _))
            have g1 : ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x)) ≫
                  (q₁.map (r.inv.app x) ≫ (L.obj x).iso.inv ≫ p₁.map (a.hom.app x)) =
                (L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫ (q₁.map (r.inv.app x) ≫
                  (L.obj x).iso.inv ≫ p₁.map (a.hom.app x))) :=
              Category.assoc ((L.obj x).iso.hom) (q₁.map (r.hom.app x))
                (q₁.map (r.inv.app x) ≫ (L.obj x).iso.inv ≫ p₁.map (a.hom.app x))
            have g2 : (L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫ (q₁.map (r.inv.app x) ≫
                  (L.obj x).iso.inv ≫ p₁.map (a.hom.app x))) =
                (L.obj x).iso.hom ≫ ((q₁.map (r.hom.app x) ≫ q₁.map (r.inv.app x)) ≫
                  ((L.obj x).iso.inv ≫ p₁.map (a.hom.app x))) :=
              congrArg (fun t => (L.obj x).iso.hom ≫ t)
                (Category.assoc (q₁.map (r.hom.app x)) (q₁.map (r.inv.app x))
                  ((L.obj x).iso.inv ≫ p₁.map (a.hom.app x))).symm
            have g3 : (L.obj x).iso.hom ≫ ((q₁.map (r.hom.app x) ≫ q₁.map (r.inv.app x)) ≫
                  ((L.obj x).iso.inv ≫ p₁.map (a.hom.app x))) =
                (L.obj x).iso.hom ≫ ((L.obj x).iso.inv ≫ p₁.map (a.hom.app x)) :=
              congrArg (fun t => (L.obj x).iso.hom ≫ t)
                ((congrArg (· ≫ ((L.obj x).iso.inv ≫ p₁.map (a.hom.app x))) hmap).trans
                  (Category.id_comp _))
            have g4 : (L.obj x).iso.hom ≫ ((L.obj x).iso.inv ≫ p₁.map (a.hom.app x)) =
                ((L.obj x).iso.hom ≫ (L.obj x).iso.inv) ≫ p₁.map (a.hom.app x) :=
              (Category.assoc ((L.obj x).iso.hom) ((L.obj x).iso.inv)
                (p₁.map (a.hom.app x))).symm
            have g5 : ((L.obj x).iso.hom ≫ (L.obj x).iso.inv) ≫ p₁.map (a.hom.app x) =
                p₁.map (a.hom.app x) :=
              (congrArg (· ≫ p₁.map (a.hom.app x))
                (Iso.hom_inv_id (L.obj x).iso)).trans (Category.id_comp _)
            exact ((g1.trans (g2.trans (g3.trans (g4.trans g5))))).symm
          exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans
            (h6.trans (h7.trans (h8.trans (h9.trans h10))))))))
        exact htail.trans hclean) hO₂'
  have first : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (CategoricalPullback.π₁ p₁ q₁) m (CategoricalPullback p₂ q₂)).obj
      ⟨L, CategoricalPullback.π₁ p₂ q₂, a⟩).IsEquivalence :=
    (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
      L (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₁ p₁ q₁) m a
      (CategoricalPullback.π₂ p₁ q₁) q₁ p₁
      (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
        p₁ q₁).symm).mp hO₁'
  exact first

/-- A map of cospans with cartesian legs induces cartesian squares on
both projections of the categorical pullbacks. -/
theorem categoricalPullback_cube
    {M₁ M₂ C₁ C₂ B₁ B₂ : Type 1}
    [Category.{0} M₁] [Category.{0} M₂] [Category.{0} C₁] [Category.{0} C₂]
    [Category.{0} B₁] [Category.{0} B₂]
    [IsGroupoid M₁] [IsGroupoid M₂] [IsGroupoid C₁] [IsGroupoid C₂]
    [IsGroupoid B₁] [IsGroupoid B₂]
    (p₁ : M₁ ⥤ B₁) (q₁ : C₁ ⥤ B₁) (p₂ : M₂ ⥤ B₂) (q₂ : C₂ ⥤ B₂)
    (m : M₂ ⥤ M₁) (c : C₂ ⥤ C₁) (b : B₂ ⥤ B₁)
    (e : m ⋙ p₁ ≅ p₂ ⋙ b) (d : c ⋙ q₁ ≅ q₂ ⋙ b)
    (L : CategoricalPullback p₂ q₂ ⥤ CategoricalPullback p₁ q₁)
    (a : L ⋙ CategoricalPullback.π₁ p₁ q₁ ≅ CategoricalPullback.π₁ p₂ q₂ ⋙ m)
    (r : L ⋙ CategoricalPullback.π₂ p₁ q₁ ≅ CategoricalPullback.π₂ p₂ q₂ ⋙ c)
    (cube : ∀ x, p₁.map (a.hom.app x) ≫ e.hom.app x.fst ≫ b.map x.iso.hom =
        (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) ≫ d.hom.app x.snd)
    (hm : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback p₁ b M₂).obj
      ⟨m, p₂, e⟩).IsEquivalence)
    (hc : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback q₁ b C₂).obj
      ⟨c, q₂, d⟩).IsEquivalence) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (CategoricalPullback.π₁ p₁ q₁) m (CategoricalPullback p₂ q₂)).obj
      ⟨L, CategoricalPullback.π₁ p₂ q₂, a⟩).IsEquivalence ∧
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (CategoricalPullback.π₂ p₁ q₁) c (CategoricalPullback p₂ q₂)).obj
      ⟨L, CategoricalPullback.π₂ p₂ q₂, r⟩).IsEquivalence := by
  haveI hm' : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      m p₂ p₁ b e).IsEquivalence := hm
  haveI hcan₂ : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂
      (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂)
        p₂ q₂)).IsEquivalence := by
    have h : Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
        (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂
        (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂)
          p₂ q₂) = 𝟭 (CategoricalPullback p₂ q₂) :=
      Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_proj p₂ q₂ (𝟭 _)
    rw [h]; infer_instance
  haveI hcan₁ : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁) p₁ q₁
      (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
        p₁ q₁)).IsEquivalence := by
    have h : Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
        (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁) p₁ q₁
        (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
          p₁ q₁) = 𝟭 (CategoricalPullback p₁ q₁) :=
      Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_proj p₁ q₁ (𝟭 _)
    rw [h]; infer_instance
  -- Second projection.
  have hO₂ : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (CategoricalPullback.π₁ p₂ q₂ ⋙ m) (CategoricalPullback.π₂ p₂ q₂) p₁ (q₂ ⋙ b)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
        (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂
        (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂)
        m p₁ b e)).IsEquivalence :=
    (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
      (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂
      (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂)
      m p₁ b e).mpr hcan₂
  have hO₁ : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (L ⋙ CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₂ q₂) p₁ (c ⋙ q₁)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
        L (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₂ p₁ q₁) c r
        (CategoricalPullback.π₁ p₁ q₁) p₁ q₁
        (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
          p₁ q₁))).IsEquivalence :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.isEquivalence_of_cube
      ⟨CategoricalPullback.π₁ p₂ q₂ ⋙ m, CategoricalPullback.π₂ p₂ q₂,
        Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
          (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂
          (CatCommSq.iso (CategoricalPullback.π₁ p₂ q₂) (CategoricalPullback.π₂ p₂ q₂) p₂ q₂)
          m p₁ b e⟩
      ⟨L ⋙ CategoricalPullback.π₁ p₁ q₁, CategoricalPullback.π₂ p₂ q₂,
        Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
          L (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₂ p₁ q₁) c r
          (CategoricalPullback.π₁ p₁ q₁) p₁ q₁
          (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
            p₁ q₁)⟩
      (𝟭 _) (𝟭 _) (𝟭 _) (𝟭 _) a.symm (Iso.refl _) (Iso.refl _) d.symm
      (by
        intro x
        simp only [Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller_hom_app,
        CategoryTheory.Limits.CategoricalPullback.catCommSq_iso_hom_app,
        CategoryTheory.Limits.CategoricalPullback.catCommSq_iso_inv_app,
        Functor.id_obj, Functor.id_map, Iso.refl_hom, Iso.symm_hom, NatTrans.id_app,
        Functor.comp_obj, Functor.comp_map, Category.id_comp, Category.assoc]
        show e.hom.app x.fst ≫ b.map x.iso.hom ≫ d.inv.app x.snd ≫ q₁.map (c.map (𝟙 x.snd)) =
          p₁.map (a.inv.app x) ≫ (L.obj x).iso.hom ≫ q₁.map (r.hom.app x)
        have htail : e.hom.app x.fst ≫ b.map x.iso.hom ≫ d.inv.app x.snd ≫
              q₁.map (c.map (𝟙 x.snd)) =
            e.hom.app x.fst ≫ b.map x.iso.hom ≫ d.inv.app x.snd :=
          (congrArg (fun t => e.hom.app x.fst ≫ b.map x.iso.hom ≫ d.inv.app x.snd ≫ t)
            ((congrArg q₁.map (CategoryTheory.Functor.map_id c _)).trans (CategoryTheory.Functor.map_id q₁ _))).trans
            (congrArg (fun t => e.hom.app x.fst ≫ t)
              ((Category.assoc (b.map x.iso.hom) (d.inv.app x.snd) (𝟙 _)).symm.trans
                (Category.comp_id _)))
        have hclean : e.hom.app x.fst ≫ b.map x.iso.hom ≫ d.inv.app x.snd =
            p₁.map (a.inv.app x) ≫ (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) := by
          refine (cancel_epi (p₁.map (a.hom.app x))).1 ?_
          have h1 : p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ b.map x.iso.hom ≫ d.inv.app x.snd) =
              p₁.map (a.hom.app x) ≫ ((e.hom.app x.fst ≫ b.map x.iso.hom) ≫ d.inv.app x.snd) :=
            congrArg (fun t => p₁.map (a.hom.app x) ≫ t)
              (Category.assoc (e.hom.app x.fst) (b.map x.iso.hom) (d.inv.app x.snd)).symm
          have h2 : p₁.map (a.hom.app x) ≫ ((e.hom.app x.fst ≫ b.map x.iso.hom) ≫ d.inv.app x.snd) =
              (p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ b.map x.iso.hom)) ≫ d.inv.app x.snd :=
            (Category.assoc (p₁.map (a.hom.app x)) (e.hom.app x.fst ≫ b.map x.iso.hom)
              (d.inv.app x.snd)).symm
          have h3 : (p₁.map (a.hom.app x) ≫ (e.hom.app x.fst ≫ b.map x.iso.hom)) ≫ d.inv.app x.snd =
              ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x) ≫ d.hom.app x.snd) ≫ d.inv.app x.snd :=
            congrArg (· ≫ d.inv.app x.snd) (cube x)
          have h4 : ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x) ≫ d.hom.app x.snd) ≫ d.inv.app x.snd =
              (L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫ (d.hom.app x.snd ≫ d.inv.app x.snd)) :=
            (Category.assoc ((L.obj x).iso.hom) (q₁.map (r.hom.app x) ≫ d.hom.app x.snd)
              (d.inv.app x.snd)).trans
              (congrArg (fun t => (L.obj x).iso.hom ≫ t)
                (Category.assoc (q₁.map (r.hom.app x)) (d.hom.app x.snd) (d.inv.app x.snd)))
          have h5 : (L.obj x).iso.hom ≫ (q₁.map (r.hom.app x) ≫
                (d.hom.app x.snd ≫ d.inv.app x.snd)) =
              (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) :=
            congrArg (fun t => (L.obj x).iso.hom ≫ t)
              ((congrArg (fun t => q₁.map (r.hom.app x) ≫ t)
                (Iso.hom_inv_id_app d x.snd)).trans (Category.comp_id _))
          have h6 : (L.obj x).iso.hom ≫ q₁.map (r.hom.app x) =
              p₁.map (a.hom.app x) ≫ (p₁.map (a.inv.app x) ≫
                (L.obj x).iso.hom ≫ q₁.map (r.hom.app x)) := by
            have hmap : p₁.map (a.hom.app x) ≫ p₁.map (a.inv.app x) = 𝟙 _ :=
              ((Functor.map_comp p₁ (a.hom.app x) (a.inv.app x)).symm).trans
                ((congrArg p₁.map (Iso.hom_inv_id_app a x)).trans (CategoryTheory.Functor.map_id p₁ _))
            exact (((Category.assoc (p₁.map (a.hom.app x)) (p₁.map (a.inv.app x))
                ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x))).symm).trans
              ((congrArg (· ≫ ((L.obj x).iso.hom ≫ q₁.map (r.hom.app x))) hmap).trans
                (Category.id_comp _))).symm
          exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
        exact htail.trans hclean) hO₂
  have second : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (CategoricalPullback.π₂ p₁ q₁) c (CategoricalPullback p₂ q₂)).obj
      ⟨L, CategoricalPullback.π₂ p₂ q₂, r⟩).IsEquivalence :=
    (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
      L (CategoricalPullback.π₂ p₂ q₂) (CategoricalPullback.π₂ p₁ q₁) c r
      (CategoricalPullback.π₁ p₁ q₁) p₁ q₁
      (CatCommSq.iso (CategoricalPullback.π₁ p₁ q₁) (CategoricalPullback.π₂ p₁ q₁)
        p₁ q₁)).mp hO₁
  exact ⟨categoricalPullback_cubeFirst p₁ q₁ p₂ q₂ m c b e d L a r cube hc, second⟩

end HodgeAtoms.Stack
