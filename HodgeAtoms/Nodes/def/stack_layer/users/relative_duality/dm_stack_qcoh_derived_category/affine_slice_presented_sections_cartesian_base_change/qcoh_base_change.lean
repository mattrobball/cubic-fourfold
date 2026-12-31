module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.unit_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped IsMulCommutative TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On the slice of the small étale site of a stack in groupoids over schemes, for a sheaf of
modules with a global presentation over an affine object `Y` and a morphism `a : Z ⟶ Y` from an
affine object, restriction of sections along `a` exhibits the sections over `Z` as the base
change of the sections over `Y` along `O(Y) → O(Z)`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change_qcoh"]
theorem affineSlice_presentedSections_isBaseChange (X : SchPseudofunctor.{u})
    {U : AlgebraicSpaceEtaleObject X} {Y Z : Over U} (a : Z ⟶ Y)
    (hY : IsAffineEtaleObject Y.left) (hZ : IsAffineEtaleObject Z.left)
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hF : Nonempty (F.over Y).Presentation)
    [IsMulCommutative (((structureSheaf X).over U).obj.obj (op Y))]
    [IsMulCommutative (((structureSheaf X).over U).obj.obj (op Z))] :
    let O := (structureSheaf X).over U
    letI : Algebra (O.obj.obj (op Y)) (O.obj.obj (op Z)) := (O.obj.map a.op).hom.toAlgebra
    letI : Module (O.obj.obj (op Y)) (F.val.obj (op Z)) := Module.compHom _ (O.obj.map a.op).hom
    ∀ [IsScalarTower (O.obj.obj (op Y)) (O.obj.obj (op Z)) (F.val.obj (op Z))],
      IsBaseChange (M := F.val.obj (op Y)) (N := F.val.obj (op Z)) (O.obj.obj (op Z))
        (show F.val.obj (op Y) →ₗ[O.obj.obj (op Y)] F.val.obj (op Z) from
          (F.val.map a.op).hom) := by
  intro O instTower
  haveI : IsIso (associatedSheafAdjunction (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).unit :=
    affineSlice_overAffine_associatedSheaf_unit_isIso X hY
  obtain ⟨M, ⟨e⟩⟩ := exists_associatedSheaf_iso_of_presentation (O.over Y)
    Over.mkIdTerminal.{u + 1, u + 1} hF
  letI : Algebra (O.obj.obj (op Y)) (O.obj.obj (op Z)) := (O.obj.map a.op).hom.toAlgebra
  letI : Module (O.obj.obj (op Z))
      (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk a))) :=
    inferInstanceAs (Module ((O.over Y).obj.obj (op (Over.mk a)))
      (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk a))))
  letI : Module (O.obj.obj (op Y))
      (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk a))) :=
    Module.compHom _ (O.obj.map a.op).hom
  letI : Module (O.obj.obj (op Y))
      (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk (𝟙 Y)))) :=
    inferInstanceAs (Module ((O.over Y).obj.obj (op (Over.mk (𝟙 Y))))
      (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk (𝟙 Y)))))
  haveI towerA : IsScalarTower (O.obj.obj (op Y)) (O.obj.obj (op Z))
      (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk a))) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  letI : Algebra (((structureSheaf X).over U).obj.obj (op Y)) (((structureSheaf X).over U).obj.obj (op Z)) :=
    (((structureSheaf X).over U).obj.map a.op).hom.toAlgebra
  letI : Module (((structureSheaf X).over U).obj.obj (op Y)) (((associatedSheafFunctor (((structureSheaf X).over U).over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj (op (Over.mk (𝟙 Y)))) :=
    inferInstanceAs (Module ((((structureSheaf X).over U).over Y).obj.obj (op (Over.mk (𝟙 Y)))) (((associatedSheafFunctor (((structureSheaf X).over U).over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj (op (Over.mk (𝟙 Y)))))
  letI : Module (((structureSheaf X).over U).obj.obj (op Z)) (((associatedSheafFunctor (((structureSheaf X).over U).over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj (op (Over.mk a))) :=
    inferInstanceAs (Module ((((structureSheaf X).over U).over Y).obj.obj (op (Over.mk a))) (((associatedSheafFunctor (((structureSheaf X).over U).over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj (op (Over.mk a))))
  letI : Module (((structureSheaf X).over U).obj.obj (op Y)) (((associatedSheafFunctor (((structureSheaf X).over U).over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj (op (Over.mk a))) :=
    Module.compHom _ (((structureSheaf X).over U).obj.map a.op).hom
  haveI towerA2 : IsScalarTower (((structureSheaf X).over U).obj.obj (op Y)) (((structureSheaf X).over U).obj.obj (op Z)) (((associatedSheafFunctor (((structureSheaf X).over U).over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj (op (Over.mk a))) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  have hA := @affineSlice_overAffine_associatedSheaf_isBaseChange X U Y Z a hY hZ M _ _ towerA2
  let eT : (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk (𝟙 Y)))) ≃ₗ[O.obj.obj (op Y)] F.val.obj (op Y) :=
    ((SheafOfModules.evaluation (O.over Y) (op (Over.mk (𝟙 Y)))).mapIso e).toLinearEquiv
  let eZ : (((associatedSheafFunctor (O.over Y) Over.mkIdTerminal.{u + 1, u + 1}).obj M).val.obj
        (op (Over.mk a))) ≃ₗ[O.obj.obj (op Z)] F.val.obj (op Z) :=
    ((SheafOfModules.evaluation (O.over Y) (op (Over.mk a))).mapIso e).toLinearEquiv
  letI : Module (O.obj.obj (op Y)) (F.val.obj (op Z)) :=
    Module.compHom _ (O.obj.map a.op).hom
  refine (IsBaseChange.iff_of_equiv_comm eT eZ ?_).mp hA
  apply LinearMap.ext
  intro m
  have hnat := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (e.hom.val.naturality
        (Over.homMk a (Category.comp_id a) : Over.mk a ⟶ Over.mk (𝟙 Y)).op)) m
  exact hnat.symm

end HodgeAtoms.Stack
