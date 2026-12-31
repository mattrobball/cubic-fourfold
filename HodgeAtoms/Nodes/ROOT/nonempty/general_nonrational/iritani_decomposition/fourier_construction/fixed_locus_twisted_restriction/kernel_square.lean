module
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Category
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Transport recovery of a differential around the square of pullbacks.
The upper comparison is the one used to pull the section kernel. -/
theorem bigJFixed_kernel_square {M U V : Type*} [Category M] [Category U] [Category V]
    (F : M ⥤ U) (L : U ⥤ V) (H : M ⥤ V) (t : F ⋙ L ≅ H)
    {A C : U} {A' C' : V} {W R : M}
    (u : L.obj A ≅ A') (k : A ⟶ F.obj W) (f : W ⟶ R) (c : F.obj R ⟶ C)
    (d : A ⟶ C) (d' : A' ⟶ C') (y : L.obj C ⟶ C') (z : H.obj R ⟶ C')
    (hk : k ≫ F.map f ≫ c = d)
    (hc : L.map c ≫ y = t.hom.app R ≫ z)
    (hd : L.map d ≫ y = u.hom ≫ d') :
    (u.inv ≫ L.map k ≫ t.hom.app W) ≫ H.map f ≫ z = d' := by
  have he : t.hom.app W ≫ H.map f = L.map (F.map f) ≫ t.hom.app R :=
    (t.hom.naturality f).symm
  rw [Category.assoc, Category.assoc, ← Category.assoc (t.hom.app W), he,
    Category.assoc (L.map (F.map f)), ← hc, ← L.map_comp_assoc, ← L.map_comp_assoc,
    Category.assoc k, hk, hd, u.inv_hom_id_assoc]

/-- Moving from the pulled dual of sections to the dual of the pulled
sections leaves the recovered differential unchanged. -/
theorem bigJFixed_kernel_section {M V : Type*} [Category M] [Category V]
    (L : M ⥤ V) {X W R : M} {A C : V} (k : A ⟶ L.obj X) (f : X ⟶ R)
    (c : L.obj R ⟶ C) (d : A ⟶ C) (χ : X ⟶ W) [IsIso χ]
    (h : k ≫ L.map f ≫ c = d) :
    (k ≫ L.map χ) ≫ L.map (inv χ ≫ f) ≫ c = d := by
  rw [Category.assoc, ← L.map_comp_assoc, IsIso.hom_inv_id_assoc, h]

end HodgeAtoms.Stack
