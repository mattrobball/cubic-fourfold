module
public import Mathlib.CategoryTheory.Triangulated.Adjunction

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Pull the shifted first arrow through an augmented site. The source
comparison uses the same shifted counit as the connecting morphism. -/
theorem bigJFixed_shifted_counit
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [HasShift F ℤ]
    {U : C ⥤ D} {R : D ⥤ C} (A : U ⊣ R) (W : D ⥤ E) (S : E ⥤ F)
    [U.CommShift ℤ] [R.CommShift ℤ] [A.CommShift ℤ] [W.CommShift ℤ] [S.CommShift ℤ]
    {K L : C} {M G : D} {N H : E}
    (a : K ⟶ L) (k : K ⟶ R.obj M) (l : L ⟶ R.obj G)
    (α : M ⟶ G) (β : N ⟶ H) (i : W.obj M ⟶ N) (f : W.obj G ⟶ H)
    (ha : a ≫ l = k ≫ R.map α) (hi : W.map α ≫ f = i ≫ β) :
    let T := U ⋙ W ⋙ S
    T.map (k⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app M) ≫
      S.map (W.map (A.counit.app (M⟦(1 : ℤ)⟧)) ≫
        (W.commShiftIso 1).hom.app M ≫ i⟦(1 : ℤ)⟧') ≫
      (S.commShiftIso 1).hom.app N ≫ (S.map β)⟦(1 : ℤ)⟧' =
    T.map (a⟦(1 : ℤ)⟧') ≫ (T.commShiftIso 1).hom.app L ≫
      (T.map l ≫ S.map (W.map (A.counit.app G) ≫ f))⟦(1 : ℤ)⟧' := by
  intro T
  have eq : T.map a ≫ T.map l ≫ S.map (W.map (A.counit.app G) ≫ f) =
      T.map k ≫ S.map (W.map (A.counit.app M) ≫ i) ≫ S.map β := by
    rw [← T.map_comp_assoc, ha, T.map_comp, Category.assoc]
    dsimp only [T, Functor.comp_map]
    have h : U.map (R.map α) ≫ A.counit.app G = A.counit.app M ≫ α := A.counit.naturality α
    rw [← S.map_comp (W.map (U.map (R.map α))), ← W.map_comp_assoc, h]
    rw [W.map_comp, Category.assoc, hi, ← Category.assoc _ i, S.map_comp _ β]
  rw [T.commShiftIso_hom_naturality_assoc, ← Functor.map_comp, eq]
  simp only [T, Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Functor.comp_map,
    Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality_assoc]
  have hc : U.map ((R.commShiftIso 1).inv.app M) ≫ A.counit.app (M⟦(1 : ℤ)⟧) =
      (U.commShiftIso 1).hom.app (R.obj M) ≫ (A.counit.app M)⟦(1 : ℤ)⟧' := by
    rw [A.shift_counit_app, Iso.hom_inv_id_app_assoc]
  simp only [← S.map_comp_assoc, ← W.map_comp_assoc, hc, Functor.commShiftIso_hom_naturality_assoc]
  simp only [Functor.map_comp, Category.assoc]
  erw [← S.map_comp_assoc (W.map ((A.counit.app M)⟦(1 : ℤ)⟧')),
    W.commShiftIso_hom_naturality (A.counit.app M) (1 : ℤ), S.map_comp, Category.assoc,
    ← S.map_comp_assoc (W.map ((U.map k)⟦(1 : ℤ)⟧')),
    W.commShiftIso_hom_naturality (U.map k) (1 : ℤ), S.map_comp, Category.assoc,
    S.commShiftIso_hom_naturality_assoc (W.map (A.counit.app M)) (1 : ℤ),
    S.commShiftIso_hom_naturality_assoc (W.map (U.map k)) (1 : ℤ)]
end HodgeAtoms.Stack
