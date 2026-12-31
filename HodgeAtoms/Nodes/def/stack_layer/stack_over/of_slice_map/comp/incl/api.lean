module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.inv.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.inv.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe u

section InclValues

variable {S : Scheme.{u}}
variable {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

/-- The image of `inclFibre T g x` under `sliceExtensionMap a` is the inclusion of the image of
`x` under `a`, as an equality of objects. -/
theorem sliceMap_obj_inclFibre_eq (a : F ⟶ H) (T : Scheme.{u}) (g : T ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMap a).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := F) T g).obj x) =
      (inclFibre (F := H) T g).obj ((a.app ⟨op (Over.mk g)⟩).toFunctor.obj x) :=
  CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq a T g) x

/-- On a morphism of the form `inclFibre T g φ`, `sliceExtensionMap a` agrees with `a` up to
`eqToHom` between the object comparisons. -/
theorem sliceExtensionMap_map_inclFibre (a : F ⟶ H) (T : Scheme.{u}) (g : T ⟶ S)
    {x y : F.obj ⟨op (Over.mk g)⟩} (φ : x ⟶ y) :
    ((sliceExtensionMap a).app ⟨op T⟩).toFunctor.map
        ((inclFibre (F := F) T g).map φ) =
      eqToHom (sliceMap_obj_inclFibre_eq a T g x) ≫
        (inclFibre (F := H) T g).map
          ((a.app ⟨op (Over.mk g)⟩).toFunctor.map φ) ≫
        eqToHom (sliceMap_obj_inclFibre_eq a T g y).symm :=
  CategoryTheory.Functor.congr_hom (sliceMap_inclFibre_eq a T g) φ

/-- The comparison of the source and target of the component of `sliceExtensionMap_comp_iso`
at `inclFibre T g x`. -/
theorem sliceExtensionMap_comp_obj_inclFibre_eq
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (a : F ⟶ H) (b : H ⟶ K)
    (T : Scheme.{u}) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMap a ≫ sliceExtensionMap b).app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := F) T g).obj x) =
      ((sliceExtensionMap (a ≫ b)).app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := F) T g).obj x) := by
  calc
    ((sliceExtensionMap a ≫ sliceExtensionMap b).app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := F) T g).obj x)
      = ((sliceExtensionMap b).app ⟨op T⟩).toFunctor.obj
          (((sliceExtensionMap a).app ⟨op T⟩).toFunctor.obj
            ((inclFibre (F := F) T g).obj x)) := by
        simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
          Functor.comp_obj]
    _ = ((sliceExtensionMap b).app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := H) T g).obj
            ((a.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) :=
        congrArg (fun z => ((sliceExtensionMap b).app ⟨op T⟩).toFunctor.obj z)
          (sliceMap_obj_inclFibre_eq a T g x)
    _ = (inclFibre (F := K) T g).obj
          ((b.app ⟨op (Over.mk g)⟩).toFunctor.obj
            ((a.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) :=
        sliceMap_obj_inclFibre_eq b T g
          ((a.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
    _ = ((sliceExtensionMap (a ≫ b)).app ⟨op T⟩).toFunctor.obj
          ((inclFibre (F := F) T g).obj x) :=
        (sliceMap_obj_inclFibre_eq (a ≫ b) T g x).symm

/-- The component at `inclFibre T g x` of `sliceExtensionMap_comp_iso` is the `eqToHom` of the
canonical comparison of source and target objects. -/
theorem sliceExtensionMap_comp_iso_hom_app_inclFibre_eq
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (a : F ⟶ H) (b : H ⟶ K)
    (T : Scheme.{u}) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMap_comp_iso hKG a b).hom.as.app ⟨op T⟩).toNatTrans.app
        ((inclFibre (F := F) T g).obj x) =
      eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq a b T g x) := by
  apply SliceExtension.hom_ext
  change (sliceExtensionMap_comp_compAt a b T ((inclFibre (F := F) T g).obj x)).1 =
    (eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq a b T g x)).1
  rw [SliceExtension.eqToHom_val]
  rfl

/-- The inverse component at `inclFibre T g x` of `sliceExtensionMap_comp_iso` is the
`eqToHom` of the reversed comparison of source and target objects. -/
theorem sliceExtensionMap_comp_iso_inv_app_inclFibre_eq
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hKG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (a : F ⟶ H) (b : H ⟶ K)
    (T : Scheme.{u}) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMap_comp_iso hKG a b).inv.as.app ⟨op T⟩).toNatTrans.app
        ((inclFibre (F := F) T g).obj x) =
      eqToHom (sliceExtensionMap_comp_obj_inclFibre_eq a b T g x).symm := by
  let y := (inclFibre (F := F) T g).obj x
  let H := sliceExtensionMap_comp_obj_inclFibre_eq a b T g x
  have hhom := sliceExtensionMap_comp_iso_hom_app_inclFibre_eq hKG a b T g x
  have hcomp :
      ((sliceExtensionMap_comp_iso hKG a b).hom.as.app ⟨op T⟩).toNatTrans.app y ≫
        ((sliceExtensionMap_comp_iso hKG a b).inv.as.app ⟨op T⟩).toNatTrans.app y =
          𝟙 _ :=
    congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app y)
      (sliceExtensionMap_comp_iso hKG a b).hom_inv_id
  change ((sliceExtensionMap_comp_iso hKG a b).hom.as.app ⟨op T⟩).toNatTrans.app y ≫
      ((sliceExtensionMap_comp_iso hKG a b).inv.as.app ⟨op T⟩).toNatTrans.app y = 𝟙 _ at hcomp
  rw [hhom] at hcomp
  have hIsIso : IsIso (eqToHom H) := inferInstance
  have hinv := IsIso.inv_eq_of_hom_inv_id hcomp
  rw [CategoryTheory.inv_eqToHom] at hinv
  exact hinv.symm

end InclValues

end HodgeAtoms.Stack
