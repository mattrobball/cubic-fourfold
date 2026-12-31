module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf sheafificationForgetAdjunction)

universe u

namespace HodgeAtoms

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}

/-- The sheafification unit is multiplicative: tensoring the units of two presheaves of modules and
applying the tensor comparisons of the inclusion of sheaves and of sheafification gives the unit of
the tensor product. -/
theorem sheafificationUnit_tensor (P Q : PresheafOfModules.{u} (ringCatSheaf R).obj) :
    ((sheafificationForgetAdjunction R).unit.app P ⊗ₘ
        (sheafificationForgetAdjunction R).unit.app Q) ≫
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) _ _ ≫
        (SheafOfModules.forget (ringCatSheaf R)).map
          (Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)) P Q) =
      (sheafificationForgetAdjunction R).unit.app (P ⊗ Q) := by
  have hadj : (sheafificationForgetAdjunction R).IsMonoidal :=
    letI := (sheafificationForgetAdjunction R).rightAdjointLaxMonoidal
    inferInstanceAs (sheafificationForgetAdjunction R).IsMonoidal
  have h := (sheafificationForgetAdjunction R).unit_app_tensor_comp_map_δ P Q
  rw [← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, Functor.Monoidal.δ_μ]
  exact (congrArg (fun φ => (sheafificationForgetAdjunction R).unit.app (P ⊗ Q) ≫ φ)
    (CategoryTheory.Functor.map_id (SheafOfModules.forget (ringCatSheaf R)) _)).trans
      (Category.comp_id _)

/-- Exterior multiplication of sheaves of modules, read on the sectionwise exterior powers through
the sheafification units, is the sectionwise wedge product. -/
theorem exteriorPowerMul_sheafificationUnit (M : SheafOfModules.{u} (ringCatSheaf R)) (i j : ℕ) :
    (((sheafificationForgetAdjunction R).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) i).obj M.val) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (SheafOfModules.exteriorPowerIso i M).inv) ⊗ₘ
      ((sheafificationForgetAdjunction R).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) j).obj M.val) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (SheafOfModules.exteriorPowerIso j M).inv)) ≫
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) _ _ ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (SheafOfModules.exteriorPowerMul M i j) =
      PresheafOfModulesOfCommRing.exteriorPowerMul (R := R.obj) M.val i j ≫
        (sheafificationForgetAdjunction R).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (i + j)).obj M.val) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map
          (SheafOfModules.exteriorPowerIso (i + j) M).inv := by
  have hmul : ((SheafOfModules.exteriorPowerIso i M).inv ⊗ₘ
        (SheafOfModules.exteriorPowerIso j M).inv) ≫ SheafOfModules.exteriorPowerMul M i j =
      Functor.LaxMonoidal.μ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)) _ _ ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (PresheafOfModulesOfCommRing.exteriorPowerMul M.val i j) ≫
        (SheafOfModules.exteriorPowerIso (i + j) M).inv := by
    rw [SheafOfModules.exteriorPowerMul_def, ← Category.assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  have hnat := (sheafificationForgetAdjunction R).unit.naturality
    (PresheafOfModulesOfCommRing.exteriorPowerMul (R := R.obj) M.val i j)
  rw [← tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
    ← Functor.map_comp, hmul, Functor.map_comp, Functor.map_comp]
  have hunit := sheafificationUnit_tensor (R := R)
    ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) i).obj M.val)
    ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) j).obj M.val)
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans hunit)).trans
    hnat.symm)).trans ?_
  exact Category.assoc _ _ _

end HodgeAtoms
