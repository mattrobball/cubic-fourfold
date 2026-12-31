module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

/-- Computing the transported action on points and returning to the
original object is the same as acting on the original points. -/
theorem ofIso_smul_point_inv {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {G H W X D : C} [MonObj G] [MonObj H] [ModObj G W]
    (e : G ≅ H) [IsMonHom e.hom] (i : W ≅ X) (g : D ⟶ H) (x : D ⟶ X) :
    letI : ModObj H X := ModObj.ofIso e i
    (g • x) ≫ i.inv = (g ≫ e.inv) • (x ≫ i.inv) := by
  letI : ModObj H X := ModObj.ofIso e i
  have h : lift g x ≫ (e.inv ⊗ₘ i.inv) = lift (g ≫ e.inv) (x ≫ i.inv) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
  rw [Hom.smul_def, Hom.smul_def, ModObj.ofIso_smul, selfLeftAction_actionHom,
    ← Category.assoc (lift g x), h, Category.assoc, Category.assoc, i.hom_inv_id,
    Category.comp_id]

end HodgeAtoms.Stack
