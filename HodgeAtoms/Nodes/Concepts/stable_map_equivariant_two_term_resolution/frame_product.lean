module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.AlgebraicGeometry.Group.Affine

public noncomputable section
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj MonObj

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- An equivariant trivialization intertwines the transported action with multiplication on the first factor of the product. -/
theorem frameProductIntertwining {G H U A W B : D} [MonObj G] [ModObj G W]
    (e : G ≅ H) (i : U ≅ A) (j : W ≅ B)
    (w : G ⊗ U ⟶ W)
    (hw : @IsModHom _ _ _ _ _ _ G _ _ W (TauCeti.freeModObj G U) _ w) :
    (H ◁ ((e.inv ⊗ₘ i.inv) ≫ w ≫ j.hom)) ≫ (e.inv ⊗ₘ j.inv) ≫ γ[G,W] ≫ j.hom =
      (α_ H H A).inv ≫ ((e.inv ⊗ₘ e.inv) ≫ μ[G] ≫ e.hom) ▷ A ≫
        (e.inv ⊗ₘ i.inv) ≫ w ≫ j.hom := by
  have he : (𝟙 G ⊗ₘ w) ≫ γ[G,W] = (α_ G G U).inv ≫ μ[G] ▷ U ≫ w := by
    rw [id_tensorHom, ← Category.assoc]
    exact hw.smul_hom.symm.trans (congrArg (· ≫ w) (TauCeti.freeMod_smul G U))
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id,
    show e.inv ⊗ₘ ((e.inv ⊗ₘ i.inv) ≫ w) =
      (e.inv ⊗ₘ (e.inv ⊗ₘ i.inv)) ≫ (𝟙 G ⊗ₘ w) by
        rw [tensorHom_comp_tensorHom, Category.comp_id],
    Category.assoc, ← Category.assoc (𝟙 G ⊗ₘ w), he]
  simp only [Category.assoc, associator_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
    Iso.hom_inv_id]

set_option backward.isDefEq.respectTransparency false in
/-- Under a faithful oplax monoidal functor, the coordinates of a trivialized action correspond to the coordinates of multiplication on the first factor. In the opposite category of commutative algebras this gives the regular comultiplication formula. -/
theorem frameProductCoordinateMap (F : C ⥤ D) [F.Faithful] [F.OplaxMonoidal]
    {H A B : C} {G U W : D} [MonObj G] [ModObj G W]
    (e : G ≅ F.obj H) (i : U ≅ F.obj A) (j : W ≅ F.obj B)
    (w : G ⊗ U ⟶ W)
    (hw : @IsModHom _ _ _ _ _ _ G _ _ W (TauCeti.freeModObj G U) _ w)
    (m : H ⊗ H ⟶ H) (b : H ⊗ A ⟶ B) (θ : H ⊗ B ⟶ B)
    (hm : F.map m = δ F H H ≫ (e.inv ⊗ₘ e.inv) ≫ μ[G] ≫ e.hom)
    (hb : F.map b = δ F H A ≫ (e.inv ⊗ₘ i.inv) ≫ w ≫ j.hom)
    (ht : F.map θ = δ F H B ≫ (e.inv ⊗ₘ j.inv) ≫ γ[G,W] ≫ j.hom) :
    (H ◁ b) ≫ θ = (α_ H H A).inv ≫ m ▷ A ≫ b := by
  apply F.map_injective
  rw [Functor.map_comp, ht, ← δ_natural_right_assoc, hb, whiskerLeft_comp,
    Category.assoc, frameProductIntertwining e i j w hw, associativity_inv_assoc,
    Functor.map_comp, Functor.map_comp, hb, ← δ_natural_left_assoc, hm]
  simp only [comp_whiskerRight, Category.assoc]

end HodgeAtoms
