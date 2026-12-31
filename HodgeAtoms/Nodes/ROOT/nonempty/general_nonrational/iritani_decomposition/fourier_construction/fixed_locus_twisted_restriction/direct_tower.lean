module
public import Mathlib.CategoryTheory.Adjunction.Basic

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Compare the two connecting maps after direct image, using the
prescribed comparison of the corrected source terms. -/
theorem bigJFixed_direct_tower
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {U : C ⥤ D} {R : D ⥤ C} (A : U ⊣ R) (W : D ⥤ E) (S : E ⥤ F)
    {K : C} {L : F} {G M Z : D} {H N Y : E}
    (a : R.obj G ⟶ K) (b : S.obj H ⟶ L)
    (k : K ≅ R.obj M) (l : L ≅ S.obj N)
    (u : M ⟶ Z) (v : N ⟶ Y) [IsIso (S.map v)]
    (d : G ⟶ Z) (e : H ⟶ Y)
    (ha : a ≫ k.hom ≫ R.map u = R.map d)
    (hb : b ≫ l.hom ≫ S.map v = S.map e)
    (f : W.obj G ⟶ H) (g : W.obj M ≅ N) (h : W.obj Z ⟶ Y)
    (hd : W.map d ≫ h = f ≫ e) (hu : W.map u ≫ h = g.hom ≫ v) :
    let T := U ⋙ W ⋙ S
    T.map a ≫ T.map k.hom ≫ S.map (W.map (A.counit.app M) ≫ g.hom) ≫ l.inv =
      S.map (W.map (A.counit.app G) ≫ f) ≫ b := by
  intro T
  have eq : U.map a ≫ U.map k.hom ≫ A.counit.app M ≫ u = A.counit.app G ≫ d := by
    rw [← A.counit_naturality u, ← U.map_comp_assoc, ← U.map_comp_assoc, Category.assoc, ha,
      A.counit_naturality d]
  apply (cancel_mono (l.hom ≫ S.map v)).mp
  simp only [Category.assoc, l.inv_hom_id_assoc, hb]
  dsimp only [T, Functor.comp_map]
  simp only [← S.map_comp, Category.assoc, ← hu, ← W.map_comp_assoc]
  rw [eq, W.map_comp, Category.assoc, hd]

end HodgeAtoms.Stack
