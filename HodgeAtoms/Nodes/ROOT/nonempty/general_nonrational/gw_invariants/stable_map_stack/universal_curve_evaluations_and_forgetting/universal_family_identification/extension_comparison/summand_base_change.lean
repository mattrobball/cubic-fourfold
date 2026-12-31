module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

public noncomputable section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁

/-- Base-change coherence of a summand-strict extension `β` of `α`: for every
`f : T' ⟶ T`, `g : T ⟶ S` and summand object `x`, the naturality isomorphism of `β` at
`SliceExtension.mk g x`, transported by `sliceExtension_map_obj`, `pullObj_mk` and the
functor equality `hFun` on summands, equals the summand inclusion of the naturality of `α`
along `Over.homMk f`.

Marked `no_expose` so GW theorems can mention the name without the kernel unfolding the
equation into stable-map fibres. -/
@[blueprint "universal_family_extension_summand_base_change"]
def SummandStrictBaseChange {C : Type u₁} [Category.{v₁} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α : F.StrongTrans G)
    (β : (sliceExtension F).StrongTrans (sliceExtension G))
    (hFun : ∀ (T : C) (g : T ⟶ S),
      ((inclFibre (F := F) T g) ⋙ (β.app ⟨op T⟩).toFunctor) =
        (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := G) T g))) : Prop :=
  ∀ (T' T : C) (f : T' ⟶ T) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
    let φ : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let hObj (T₀ : C) (g₀ : T₀ ⟶ S) (x₀ : F.obj ⟨op (Over.mk g₀)⟩) :
        ((β.app ⟨op T₀⟩).toFunctor.obj (SliceExtension.mk g₀ x₀)) =
          SliceExtension.mk g₀ ((α.app ⟨op (Over.mk g₀)⟩).toFunctor.obj x₀) :=
      Functor.congr_obj (hFun T₀ g₀) x₀
    ((eqToIso
        (((congrArg ((β.app ⟨op T'⟩).toFunctor.obj)
            (sliceExtension_map_obj (F := F) f (SliceExtension.mk g x))).trans
          (congrArg ((β.app ⟨op T'⟩).toFunctor.obj)
            (pullObj_mk (F := F) φ x).symm)).trans
          (hObj T' (f ≫ g) ((F.map φ.op.toLoc).toFunctor.obj x)))).symm ≪≫
      β.naturalityObjIso f.op.toLoc (SliceExtension.mk g x) ≪≫
      eqToIso
        (((congrArg (((sliceExtension G).map f.op.toLoc).toFunctor.obj)
            (hObj T g x)).trans
          (sliceExtension_map_obj (F := G) f
            (SliceExtension.mk g
              ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))).trans
          (pullObj_mk (F := G) φ
            ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm)) =
    (inclFibre (F := G) T' (f ≫ g)).mapIso
      (α.naturalityObjIso φ.op.toLoc x)

/-- The defining equation of `SummandStrictBaseChange`, with the auxiliary `φ` and
`hObj` makers inlined: the naturality isomorphism of `β` at a summand object, transported
by the slice-extension computation rules and the functor equality `hFun` on summands,
equals the summand inclusion of the naturality isomorphism of `α`. -/
theorem summandStrictBaseChange_iff {C : Type u₁} [Category.{v₁} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {α : F.StrongTrans G}
    {β : (sliceExtension F).StrongTrans (sliceExtension G)}
    {hFun : ∀ (T : C) (g : T ⟶ S),
      ((inclFibre (F := F) T g) ⋙ (β.app ⟨op T⟩).toFunctor) =
        (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := G) T g))} :
    SummandStrictBaseChange α β hFun ↔
    ∀ (T' T : C) (f : T' ⟶ T) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      ((eqToIso
          (((congrArg ((β.app ⟨op T'⟩).toFunctor.obj)
              (sliceExtension_map_obj (F := F) f (SliceExtension.mk g x))).trans
            (congrArg ((β.app ⟨op T'⟩).toFunctor.obj)
              (pullObj_mk (F := F) ((Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)) x).symm)).trans
            (Functor.congr_obj (hFun T' (f ≫ g))
              ((F.map ((Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)).op.toLoc).toFunctor.obj x)))).symm ≪≫
        β.naturalityObjIso f.op.toLoc (SliceExtension.mk g x) ≪≫
        eqToIso
          (((congrArg (((sliceExtension G).map f.op.toLoc).toFunctor.obj)
              (Functor.congr_obj (hFun T g) x)).trans
            (sliceExtension_map_obj (F := G) f
              (SliceExtension.mk g
                ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))).trans
            (pullObj_mk (F := G) ((Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g))
              ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm)) =
      (inclFibre (F := G) T' (f ≫ g)).mapIso
        (α.naturalityObjIso ((Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)).op.toLoc x) :=
  Iff.rfl

end HodgeAtoms.Stack
