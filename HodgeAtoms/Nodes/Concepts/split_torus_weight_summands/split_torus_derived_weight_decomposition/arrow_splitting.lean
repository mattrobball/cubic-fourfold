module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.Images
import StacksFrontier.AlgebraicGeometry.Quot.FreeComplexLocalSplitting

public section
open CategoryTheory Limits
namespace HodgeAtoms

/-- An arrow restricted to the images of commuting idempotents represents
any splitting of the induced endomorphism after applying a functor. -/
theorem arrow_image_splitting {C D : Type*} [Category* C] [Category* D]
    {X Y : C} (f : X ⟶ Y) (p : X ⟶ X) (q : Y ⟶ Y)
    [HasImage p] [HasImage q] [Epi (factorThruImage p)] [Epi (factorThruImage q)]
    (hp : p ≫ p = p) (hq : q ≫ q = q) (w : p ≫ f = f ≫ q)
    (g : image p ⟶ image q) (hg : g ≫ image.ι q = image.ι p ≫ f)
    (F : Arrow C ⥤ D) {K B : D} (v : F.obj (Arrow.mk f) ≅ K)
    (i : B ⟶ K) (r : K ⟶ B) (hi : i ≫ r = 𝟙 B)
    (he : F.map (Arrow.homMk (f := Arrow.mk f) (g := Arrow.mk f) p q w) ≫ v.hom =
      v.hom ≫ r ≫ i) : Nonempty (F.obj (Arrow.mk g) ≅ B) := by
  have split {A : C} (a : A ⟶ A) [HasImage a] [Epi (factorThruImage a)]
      (h : a ≫ a = a) : image.ι a ≫ factorThruImage a = 𝟙 _ := by
    apply (cancel_epi (factorThruImage a)).mp
    apply (cancel_mono (image.ι a)).mp
    rw [← Category.assoc, image.fac, Category.assoc, image.fac, h, Category.comp_id, image.fac]
  let u : Arrow.mk g ⟶ Arrow.mk f := Arrow.homMk (image.ι p) (image.ι q) hg.symm
  have hw : factorThruImage p ≫ g = f ≫ factorThruImage q := by
    apply (cancel_mono (image.ι q)).mp
    rw [Category.assoc, hg, ← Category.assoc, image.fac, Category.assoc, image.fac, w]
  let t : Arrow.mk f ⟶ Arrow.mk g := Arrow.homMk (factorThruImage p) (factorThruImage q) hw
  have hut : u ≫ t = 𝟙 _ := Arrow.hom_ext _ _ (split p hp) (split q hq)
  have htu : t ≫ u = Arrow.homMk p q w := Arrow.hom_ext _ _ (image.fac p) (image.fac q)
  refine ⟨Stacks.AlgebraicGeometry.Space.isoOfRetractOfFactor (F.map u) (F.map t)
    (by rw [← F.map_comp, hut, F.map_id]) (v.hom ≫ r) (i ≫ v.inv) ?_ ?_⟩
  · rw [← F.map_comp, htu, Category.assoc, ← Category.assoc r, ← Category.assoc,
      ← he, Category.assoc, v.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, v.inv_hom_id_assoc, hi]

end HodgeAtoms
