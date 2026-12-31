module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_shift.api

public section
open CategoryTheory DerivedCategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A normalized closed endpoint and a projected smooth endpoint identify the shifted boundary after applying the projection. -/
theorem towerBoundary_paste
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ]
    {M G : A} (d : M ⟶ G) {N : B} (m : N ⟶ F.obj M)
    {I P Z : DerivedCategory A} (a : I ⟶ Z)
    (b : Z ⟶ ((singleFunctor A 0).obj M)⟦(1 : ℤ)⟧)
    (s : P ≅ (singleFunctor A 0).obj G)
    {J Y X : DerivedCategory B} (i : L.obj P ≅ X) (k : L.obj I ≅ J)
    (r : J ⟶ Y) (y : Y ⟶ (singleFunctor B (-1)).obj N)
    (p : X ⟶ (singleFunctor B 0).obj (F.obj G))
    (c : ∀ j : ℤ, ∀ T : A, L.obj ((singleFunctor A j).obj T) ⟶
      (singleFunctor B j).obj (F.obj T))
    (hi : i.hom ≫ p = L.map s.hom ≫ c 0 G)
    (hn : L.map ((singleFunctor A 0).map d) ≫ c 0 G =
      c 0 M ≫ (singleFunctor B 0).map (F.map d))
    (hs : L.map (((singleFunctors A).shiftIso 1 (-1) 0 (by decide)).hom.app M) ≫ c (-1) M =
      (L.commShiftIso 1).hom.app ((singleFunctor A 0).obj M) ≫ (c 0 M)⟦(1 : ℤ)⟧' ≫
        ((singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app (F.obj M))
    (hk : k.hom ≫ r ≫ y ≫ (singleFunctor B (-1)).map m =
      L.map (a ≫ b ≫ ((singleFunctors A).shiftIso 1 (-1) 0 (by decide)).hom.app M) ≫ c (-1) M) :
    (L.map (a ≫ b ≫ ((singleFunctor A 0).map d)⟦(1 : ℤ)⟧' ≫ s.inv⟦(1 : ℤ)⟧') ≫
      (L.commShiftIso 1).hom.app P ≫ i.hom⟦(1 : ℤ)⟧') ≫
      p⟦(1 : ℤ)⟧' ≫ ((singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app (F.obj G) =
    k.hom ≫ r ≫ y ≫ (singleFunctor B (-1)).map (m ≫ F.map d) := by
  have hn' := ((singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.naturality (F.map d)
  dsimp only [Functor.comp_map] at hn'
  have hs' := (L.commShiftIso (1 : ℤ)).hom.naturality
    (((singleFunctor A 0).map d) ≫ s.inv)
  dsimp only [Functor.comp_map] at hs'
  have hc : L.map (((singleFunctor A 0).map d) ≫ s.inv) ≫ i.hom ≫ p =
      c 0 M ≫ (singleFunctor B 0).map (F.map d) := by
    rw [hi, ← L.map_comp_assoc, Category.assoc, s.inv_hom_id, Category.comp_id, hn]
  rw [← Functor.map_comp (shiftFunctor _ (1 : ℤ)), L.map_comp, L.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc _ ((L.commShiftIso (1 : ℤ)).hom.app P), hs']
  simp only [Category.assoc, ← Functor.map_comp_assoc (shiftFunctor _ (1 : ℤ)), hc]
  rw [(singleFunctor B (-1)).map_comp]
  simp only [← Category.assoc] at hk ⊢
  rw [hk]
  simp only [Functor.map_comp, Category.assoc, hs, hn']

end HodgeAtoms.Stack
