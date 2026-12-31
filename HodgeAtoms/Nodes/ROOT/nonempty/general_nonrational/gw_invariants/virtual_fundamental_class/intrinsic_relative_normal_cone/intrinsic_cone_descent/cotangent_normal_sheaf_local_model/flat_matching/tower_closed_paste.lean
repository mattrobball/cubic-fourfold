module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_chart_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_boundary_paste
public section
open CategoryTheory DerivedCategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe v w
/-- The normalized comparison for the closed immersion gives the required composite with the shifted projection. -/
theorem towerBoundary_closedPaste
    {A B : Type v} [Category.{w} A] [Category.{w} B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
    (F : A ⥤ B) (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ]
    {M G : A} (d : M ⟶ G) {N : B} (m : N ⟶ F.obj M)
    {I P Z : DerivedCategory A}
    (b : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅ ((singleFunctor A 0).obj M)⟦(1 : ℤ)⟧)
    (s : P ≅ (singleFunctor A 0).obj G)
    {J Y X : DerivedCategory B} (i : L.obj P ≅ X)
    (u : I ≅ Z) (bc : L.obj Z ⟶ Y) [IsIso bc] (r : J ⟶ Y) [IsIso r]
    (y : (DerivedCategory.TStructure.t.truncGE (-1)).obj Y ≅ ((singleFunctor B 0).obj N)⟦(1 : ℤ)⟧)
    (p : X ⟶ (singleFunctor B 0).obj (F.obj G))
    (c : ∀ j : ℤ, ∀ T : A, L.obj ((singleFunctor A j).obj T) ⟶
      (singleFunctor B j).obj (F.obj T))
    (hi : i.hom ≫ p = L.map s.hom ≫ c 0 G)
    (hn : L.map ((singleFunctor A 0).map d) ≫ c 0 G =
      c 0 M ≫ (singleFunctor B 0).map (F.map d))
    (hs : L.map (((singleFunctors A).shiftIso 1 (-1) 0 (by decide)).hom.app M) ≫ c (-1) M =
      (L.commShiftIso 1).hom.app ((singleFunctor A 0).obj M) ≫ (c 0 M)⟦(1 : ℤ)⟧' ≫
        ((singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app (F.obj M))
    (bc' : L.obj Z ⟶ Y) (hbc : bc = bc')
    (hk : L.map u.hom ≫ bc' ≫ conormalTruncationMap y ≫ (singleFunctor B (-1)).map m =
      L.map (conormalTruncationMap b) ≫ c (-1) M) :
    let k := (L.mapIso u ≪≫ asIso bc) ≪≫ (asIso r).symm
    (L.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app I ≫ b.hom ≫ ((singleFunctor A 0).map d)⟦(1 : ℤ)⟧' ≫ s.inv⟦(1 : ℤ)⟧') ≫
      (L.commShiftIso 1).hom.app P ≫ i.hom⟦(1 : ℤ)⟧') ≫
      p⟦(1 : ℤ)⟧' ≫ ((singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app (F.obj G) =
    k.hom ≫ r ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app Y ≫ y.hom ≫
      ((singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app N) ≫ (singleFunctor B (-1)).map (m ≫ F.map d) := by
  intro k
  erw [← conormalTruncationMap_def y]
  refine towerBoundary_paste F L d m _ b.hom s i k r (conormalTruncationMap y) p c hi hn hs ?_
  erw [← conormalTruncationMap_def b]
  rw [← hbc] at hk
  dsimp only [k, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.mapIso_hom]
  rw [Category.assoc, IsIso.inv_hom_id_assoc, Category.assoc]
  exact hk

end HodgeAtoms.Stack
