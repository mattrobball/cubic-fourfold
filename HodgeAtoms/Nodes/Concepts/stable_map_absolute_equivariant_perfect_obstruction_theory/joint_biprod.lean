module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public section
open CategoryTheory Limits
namespace HodgeAtoms
/-- Cancel a pair of maps by adding the images of the two biproduct projectors. -/
theorem jointCancelMappedBiprod
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X Y Z : C} [HasBinaryBiproduct Y Z]
    (f : X ⟶ Y) (g : X ⟶ Z) (hm : Mono (F.map (biprod.lift f g)))
    {W : D} (v v' : W ⟶ F.obj X)
    (hf : v ≫ F.map f = v' ≫ F.map f)
    (hg : v ≫ F.map g = v' ≫ F.map g) : v = v' := by
  apply (cancel_mono (F.map (biprod.lift f g))).mp
  have e : biprod.lift f g = f ≫ biprod.inl + g ≫ biprod.inr := by
    rw [← Category.comp_id (biprod.lift f g), ← biprod.total, Preadditive.comp_add,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  rw [e, F.map_add, F.map_comp, F.map_comp, Preadditive.comp_add, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc v, hf, hg, Category.assoc, Category.assoc]

end HodgeAtoms
