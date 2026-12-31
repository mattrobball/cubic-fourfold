module
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
public section
open CategoryTheory
open Stacks.CategoryTheory.Limits.CategoricalPullback
namespace HodgeAtoms

/-- Cancel a cartesian square when the two horizontal composites are
identified with the outer edges by specified natural isomorphisms. -/
theorem bigJFixed_paste_cancel
    {X Y Z M T W : Type*} [Category* X] [Category* Y] [Category* Z]
    [Category* M] [Category* T] [Category* W]
    (a : Z ⥤ Y) (u : Z ⥤ W) (p : Y ⥤ T) (c : W ⥤ T) (α : a ⋙ p ≅ u ⋙ c)
    (d : Y ⥤ X) (f : X ⥤ M) (g : T ⥤ M) (β : d ⋙ f ≅ p ⋙ g)
    (k : Z ⥤ X) (b : W ⥤ M) (o : k ⋙ f ≅ u ⋙ b)
    (e : a ⋙ d ≅ k) (v : c ⋙ g ≅ b)
    (hβ : (squareComparison d p f g β).IsEquivalence)
    (ho : (squareComparison k u f b o).IsEquivalence)
    (h : ∀ x, f.map (e.hom.app x) ≫ o.hom.app x =
      β.hom.app (a.obj x) ≫ g.map (α.hom.app x) ≫ v.hom.app (u.obj x)) :
    (squareComparison a u p c α).IsEquivalence := by
  apply (isEquivalence_squareComparison_paste_iff a u p c α d f g β).mp
  let t := pasteFiller a u p c α d f g β
  apply (isEquivalence_squareComparison_congr_top (a ⋙ d) u f (c ⋙ g) t k e).mpr
  let z := topIsoFiller (a ⋙ d) u f (c ⋙ g) t k e
  apply (isEquivalence_squareComparison_iff_of_transfer k u f (c ⋙ g) z u f b o
    (𝟭 W) (𝟭 M) u.rightUnitor f.rightUnitor (b.leftUnitor ≪≫ v.symm ≪≫ (c ⋙ g).rightUnitor.symm)
    ?_).mpr ho
  intro x
  simp only [z,t,topIsoFiller_hom_app,pasteFiller_hom_app,Functor.rightUnitor_inv_app,
    Functor.rightUnitor_hom_app,Functor.id_map,Iso.trans_inv,Iso.symm_inv,NatTrans.comp_app,
    Functor.leftUnitor_inv_app,Category.id_comp,Category.assoc]
  erw [b.map_id, Category.comp_id, Category.id_comp, ← h, ← Category.assoc, ← f.map_comp, e.inv_hom_id_app, f.map_id, Category.id_comp]

end HodgeAtoms
