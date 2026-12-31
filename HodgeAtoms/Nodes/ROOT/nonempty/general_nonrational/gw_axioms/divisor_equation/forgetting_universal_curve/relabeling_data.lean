module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u u₁ v₁ w w'

/-- Fibre functor of the marking-relabeling transformation on a closed sub-pseudofunctor `P`
of `markedMapSlicePseudofunctor sY m`, acting on objects and arrows via
`PrestableMap.reindexFunctor σ.toEmbedding`. -/
def markedMapReindexSliceApp
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (S : LocallyDiscrete (Over B)ᵒᵖ) :
    (P.fullsubcategory.obj S) ⥤ (P.fullsubcategory.obj S) where
  obj η := ⟨⟨⟨η.obj.of.obj.reindex σ.toEmbedding, η.obj.of.property⟩⟩, hP S η.obj η.property⟩
  map φ :=
    ObjectProperty.homMk (Core.isoMk (ObjectProperty.isoMk _
      ((TauCeti.AlgebraicGeometry.PrestableMap.reindexFunctor σ.toEmbedding).mapIso
        ((ObjectProperty.ι _).mapIso φ.hom.iso)))).hom
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
    apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
    apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
    rfl

/-- Component isomorphism for pullback naturality of `markedMapReindexSliceApp`:
the identity on underlying curves. -/
@[no_expose] def markedMapReindexSliceNatObj
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S T : LocallyDiscrete (Over B)ᵒᵖ} (f : S ⟶ T)
    (η : P.fullsubcategory.obj S) :
    ((P.fullsubcategory.map f).toFunctor ⋙
        (markedMapReindexSliceApp sY m P σ hP T)).obj η ≅
      ((markedMapReindexSliceApp sY m P σ hP S) ⋙
        (P.fullsubcategory.map f).toFunctor).obj η :=
  ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
    (TauCeti.AlgebraicGeometry.PrestableMap.isoMk
      (TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk (Iso.refl _)
        (Category.id_comp _) (fun _ => Category.comp_id _))
      (by
        erw [TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk_hom_hom]
        exact Category.id_comp _))))

/-- Pullback compatibility of a strong transformation `rSlice : P.fullsubcategory ⟶ P.fullsubcategory`
whose fibre functors equal `markedMapReindexSliceApp`: its naturality isomorphisms coincide with
`markedMapReindexSliceNatObj`. -/
@[no_expose] def IsMarkedMapReindexSliceNat
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (rSlice : P.fullsubcategory ⟶ P.fullsubcategory)
    (hApp : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ),
      (rSlice.app S).toFunctor = markedMapReindexSliceApp sY m P σ hP S) : Prop :=
  ∀ (S T : LocallyDiscrete (Over B)ᵒᵖ) (f : S ⟶ T) (η : P.fullsubcategory.obj S),
    let hdom : (P.fullsubcategory.map f ≫ rSlice.app T).toFunctor.obj η =
        ((P.fullsubcategory.map f).toFunctor ⋙
          markedMapReindexSliceApp sY m P σ hP T).obj η :=
      congrArg (fun F : P.fullsubcategory.obj T ⥤ P.fullsubcategory.obj T =>
        F.obj ((P.fullsubcategory.map f).toFunctor.obj η)) (hApp T)
    let hcod : (rSlice.app S ≫ P.fullsubcategory.map f).toFunctor.obj η =
        (markedMapReindexSliceApp sY m P σ hP S ⋙
          (P.fullsubcategory.map f).toFunctor).obj η :=
      congrArg (fun F : P.fullsubcategory.obj S ⥤ P.fullsubcategory.obj S =>
        (P.fullsubcategory.map f).toFunctor.obj (F.obj η)) (hApp S)
    (rSlice.naturality f).hom.toNatTrans.app η ≫ eqToHom hcod =
      eqToHom hdom ≫ (markedMapReindexSliceNatObj sY m P σ hP f η).hom


end HodgeAtoms.Stack
