module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace HodgeAtoms

/-- The shear automorphism `(g, y) ↦ (g, g • y)` of `G × Y`, for a group object `G`
acting on `Y` in a category with binary products. -/
@[blueprint "HodgeAtoms.shear"]
noncomputable def shear {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [GrpObj G] (Y : C) [ModObj G Y] : G ⊗ Y ≅ G ⊗ Y where
  hom := lift (fst G Y) (fst G Y • snd G Y)
  inv := lift (fst G Y) ((fst G Y)⁻¹ • snd G Y)
  hom_inv_id := by
    ext
    · simp
    · simp [ModObj.comp_smul, smul_smul, GrpObj.comp_inv]
  inv_hom_id := by
    ext
    · simp
    · simp [ModObj.comp_smul, smul_smul]

/-- The shear isomorphism `G × Y → G × Y` contains the action morphism as its second
component. -/
@[blueprint "HodgeAtoms.shear_hom_snd"]
theorem shear_hom_snd {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [GrpObj G] (Y : C) [ModObj G Y] : (shear G Y).hom ≫ snd G Y = γ[G, Y] := by
  simp [shear, Hom.smul_def]

end HodgeAtoms
