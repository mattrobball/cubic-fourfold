module
public import Mathlib.CategoryTheory.Adjunction.Basic

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Compare two descended boundary maps through their corrected targets.
The correction need only become invertible after direct image. -/
theorem bigJFixed_tower_mate
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {U : C ⥤ D} {R : D ⥤ C} {V : E ⥤ F} {S : F ⥤ E}
    (A : U ⊣ R) (B : V ⊣ S) (T : D ⥤ F)
    {X K : C} {Y L : E} {G M Z : D} {H N W : F}
    (a : X ⟶ K) (b : Y ⟶ L)
    (x : X ≅ R.obj G) (y : Y ≅ S.obj H) (k : K ≅ R.obj M) (l : L ≅ S.obj N)
    (u : M ⟶ Z) (v : N ⟶ W) [IsIso (S.map v)]
    (d : G ⟶ Z) (e : H ⟶ W)
    (ha : a ≫ k.hom ≫ R.map u = x.hom ≫ R.map d)
    (hb : b ≫ l.hom ≫ S.map v = y.hom ≫ S.map e)
    (f : T.obj G ⟶ H) (g : T.obj M ≅ N) (h : T.obj Z ⟶ W)
    (hd : T.map d ≫ h = f ≫ e) (hu : T.map u ≫ h = g.hom ≫ v)
    [IsIso (A.counit.app M)] [IsIso (B.counit.app N)]
    (j : U.obj X ≅ G) (j' : V.obj Y ≅ H)
    (hj : j.hom = U.map x.hom ≫ A.counit.app G)
    (hj' : j'.hom = V.map y.hom ≫ B.counit.app H)
    {P : E} (p : V.obj P ≅ T.obj (U.obj X)) :
    ∃ i : T.obj (U.obj K) ≅ V.obj L,
      T.map (U.map a) ≫ i.hom = T.map j.hom ≫ f ≫ j'.inv ≫ V.map b := by
  let m := U.mapIso k ≪≫ asIso (A.counit.app M)
  let n := V.mapIso l ≪≫ asIso (B.counit.app N)
  have am : U.map a ≫ m.hom ≫ u = j.hom ≫ d := by
    change U.map a ≫ (U.map k.hom ≫ A.counit.app M) ≫ u = _
    rw [hj, Category.assoc, ← A.counit_naturality u, ← U.map_comp_assoc,
      ← U.map_comp_assoc, Category.assoc, ha, U.map_comp, Category.assoc,
      A.counit_naturality d, Category.assoc]
  have bn : V.map b ≫ n.hom ≫ v = j'.hom ≫ e := by
    change V.map b ≫ (V.map l.hom ≫ B.counit.app N) ≫ v = _
    rw [hj', Category.assoc, ← B.counit_naturality v, ← V.map_comp_assoc,
      ← V.map_comp_assoc, Category.assoc, hb, V.map_comp, Category.assoc,
      B.counit_naturality e, Category.assoc]
  refine ⟨T.mapIso m ≪≫ g ≪≫ n.symm, ?_⟩
  apply (cancel_mono n.hom).mp
  apply (cancel_epi p.hom).mp
  apply (B.homEquiv _ _).injective
  apply (cancel_mono (S.map v)).mp
  rw [← B.homEquiv_naturality_right, ← B.homEquiv_naturality_right]
  congr 1
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, bn, ← hu]
  rw [← T.map_comp_assoc, ← T.map_comp_assoc, Category.assoc, am, T.map_comp, Category.assoc, hd]
end HodgeAtoms.Stack
