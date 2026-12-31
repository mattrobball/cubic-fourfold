module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The underlying curve morphism of `markedMapReindexSliceNatObj` is the identity. -/
theorem markedMapReindexSliceNatObj_hom_curve_hom
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S T : LocallyDiscrete (Over B)ᵒᵖ} (f : S ⟶ T)
    (η : P.fullsubcategory.obj S) :
    (markedMapReindexSliceNatObj sY m P σ hP f η).hom.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
  dsimp only [markedMapReindexSliceNatObj]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve,
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk_hom_hom]
  rfl

/-- Introduce the relabeling pullback law from its component equations. -/
theorem IsMarkedMapReindexSliceNat.intro
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (rSlice : P.fullsubcategory ⟶ P.fullsubcategory)
    (hApp : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ),
      (rSlice.app S).toFunctor = markedMapReindexSliceApp sY m P σ hP S)
    (h :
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
          eqToHom hdom ≫ (markedMapReindexSliceNatObj sY m P σ hP f η).hom) :
    IsMarkedMapReindexSliceNat sY m P σ hP rSlice hApp := h

theorem markedMapReindexSliceApp_map_curve_hom
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (U : LocallyDiscrete (Over B)ᵒᵖ)
    {a b : P.fullsubcategory.obj U} (ψ : a ⟶ b) :
    ((markedMapReindexSliceApp sY m P σ hP U).map ψ).hom.iso.hom.hom.curve.hom =
      ψ.hom.iso.hom.hom.curve.hom := by
  dsimp only [markedMapReindexSliceApp]
  rfl

end HodgeAtoms.Stack
