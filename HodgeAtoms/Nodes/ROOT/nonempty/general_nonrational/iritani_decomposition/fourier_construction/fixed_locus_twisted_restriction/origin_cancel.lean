module
public import Mathlib.CategoryTheory.Monoidal.Functor
public section
open CategoryTheory Functor.Monoidal MonoidalCategory
namespace HodgeAtoms

/-- Two measurements in the same frame, the first with multiplier one,
determine the transition after cancellation of the common comparison. -/
theorem bigJFixed_origin_cancel {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (A : C ⥤ D) [A.Monoidal]
    {X Y Z U : D} (f : 𝟙_ D ⟶ X) (g : 𝟙_ D ⟶ Y) (κ : X ⟶ Y)
    (a : X ⟶ Z) (b : Y ⟶ Z) (w : Z ⟶ U) [IsIso b] [IsIso w] (q : 𝟙_ D ⟶ U)
    (d : 𝟙_ C ⟶ 𝟙_ C) (hc : a = κ ≫ b)
    (hf : f ≫ a ≫ w = ((εIso A).hom ≫ A.map (𝟙 (𝟙_ C)) ≫ (εIso A).inv) ≫ q)
    (hg : g ≫ b ≫ w = ((εIso A).hom ≫ A.map d ≫ (εIso A).inv) ≫ q) :
    g = ((εIso A).hom ≫ A.map d ≫ (εIso A).inv) ≫ f ≫ κ := by
  rw [Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.id_comp, hc, Category.assoc] at hf
  apply (cancel_mono (b ≫ w)).mp
  rw [hg, ← hf]
  simp only [Category.assoc]

end HodgeAtoms
