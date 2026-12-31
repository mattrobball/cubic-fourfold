module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Keep the actual connecting morphism when decomposing the middle
term of a pushed triangle into the two direct images. -/
theorem bigJFixed_biprod_boundary {A T : Type*} [Category* A] [Preadditive A] [HasBinaryBiproducts A]
    [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [HasBinaryBiproducts T]
    (G : A ⥤ T) [G.Additive] {X L R Z : A} {a : X ⟶ L} {b : X ⟶ R} {c : L ⟶ Z} {d : R ⟶ Z}
    {δ : G.obj Z ⟶ (G.obj X)⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk (G.map (biprod.lift a b)) (G.map (biprod.desc c d)) δ ∈ distTriang T)
    {L' R' Z' : T} (j : G.obj L ≅ L') (k : G.obj R ≅ R') (m : G.obj Z ≅ Z')
    {a' : G.obj X ⟶ L'} {b' : G.obj X ⟶ R'} {c' : L' ⟶ Z'} {d' : R' ⟶ Z'}
    (ha : G.map a ≫ j.hom = a') (hb : G.map b ≫ k.hom = b')
    (hc : G.map c ≫ m.hom = j.hom ≫ c') (hd : G.map d ≫ m.hom = k.hom ≫ d') :
    Triangle.mk (biprod.lift a' b') (biprod.desc c' d') (m.inv ≫ δ) ∈ distTriang T := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts G
  refine isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ (Iso.refl _) (biprod.mapIso j.symm k.symm ≪≫ (G.mapBiprod L R).symm) m.symm
      ?_ ?_ ?_)
  · have ha' : G.map a = a' ≫ j.inv := by rw [← ha,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    have hb' : G.map b = b' ≫ k.inv := by rw [← hb,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    dsimp only [Triangle.mk_mor₁, Iso.symm_hom, Iso.trans_hom, biprod.mapIso_hom]
    rw [← cancel_mono (G.mapBiprod L R).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext
    · simp [← Functor.map_comp, ha']
    · simp [← Functor.map_comp, hb']
  · have hc' : j.inv ≫ G.map c = c' ≫ m.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hd' : k.inv ≫ G.map d = d' ≫ m.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [Triangle.mk_mor₂, Iso.symm_hom, Iso.trans_hom, biprod.mapIso_hom]
    apply biprod.hom_ext'
    · simp [← Functor.map_comp, hc']
    · simp [← Functor.map_comp, hd']
  · simp

end HodgeAtoms.Stack
