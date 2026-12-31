module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u u₁ v₁ w w'




/-- Coherent comparison of a morphism `qLeft : S₁ ⟶ S₂` of pseudofunctors on `Cᵒᵖ` identified with
`sliceExtension F` and `sliceExtension G` against a slice strong transformation `qSlice : F ⟶ G`,
including the pullback compatibility square. -/
def IsCoherentSliceComparison
    {C : Type u₁} [Category.{v₁} C] {B : C}
    {F G : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {S₁ S₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    (h₁ : S₁ = sliceExtension F) (h₂ : S₂ = sliceExtension G)
    (qSlice : F ⟶ G) (qLeft : S₁ ⟶ S₂) : Prop :=
  let qLeft' : sliceExtension F ⟶ sliceExtension G := h₁ ▸ h₂ ▸ qLeft
  ∃ (qCoh : ∀ (R : C) (g : R ⟶ B),
        inclFibre (F := F) R g ⋙ (qLeft'.app ⟨op R⟩).toFunctor ≅
          (qSlice.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g),
    ∀ (R R' : C) (f : R' ⟶ R) (g : R ⟶ B)
        (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      let pullF : ((sliceExtension F).map f.op.toLoc).toFunctor.obj
          ((inclFibre (F := F) R g).obj x) ≅
          (inclFibre (F := F) R' (f ≫ g)).obj
            ((F.map fOver.op.toLoc).toFunctor.obj x) :=
        eqToIso (pullObj_mk (F := F) fOver x).symm
      let pullG : ((sliceExtension G).map f.op.toLoc).toFunctor.obj
          ((inclFibre (F := G) R g).obj ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) ≅
          (inclFibre (F := G) R' (f ≫ g)).obj
            ((G.map fOver.op.toLoc).toFunctor.obj
              ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) :=
        eqToIso (pullObj_mk (F := G) fOver ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) ≫
        pullG.hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map
          (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x) =
        ((qLeft'.naturality f.op.toLoc).inv.toNatTrans).app ((inclFibre (F := F) R g).obj x) ≫
        (qLeft'.app ⟨op R'⟩).toFunctor.map pullF.hom ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x)

end HodgeAtoms.Stack
