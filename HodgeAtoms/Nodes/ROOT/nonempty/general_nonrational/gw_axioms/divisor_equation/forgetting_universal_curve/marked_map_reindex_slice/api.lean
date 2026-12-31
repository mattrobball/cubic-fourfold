module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The fibre functor of `markedMapReindexSlice` over `S` is `markedMapReindexSliceApp`. -/
theorem markedMapReindexSlice_app
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (S : LocallyDiscrete (Over B)ᵒᵖ) :
    ((markedMapReindexSlice sY m P σ hP).app S).toFunctor =
      markedMapReindexSliceApp sY m P σ hP S := by
  rfl

/-- `markedMapReindexSlice` satisfies `IsMarkedMapReindexSliceNat`. -/
theorem markedMapReindexSlice_isNat
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩) :
    IsMarkedMapReindexSliceNat sY m P σ hP (markedMapReindexSlice sY m P σ hP)
      (markedMapReindexSlice_app sY m P σ hP) := by
  apply IsMarkedMapReindexSliceNat.intro
  intro S T f η
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  all_goals rfl

/-- When the inverse permutation also preserves `P`, each fibre functor of `markedMapReindexSlice`
is an equivalence of categories. -/
theorem markedMapReindexSlice_isEquivalence
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (hPInv : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.symm.toEmbedding, η.of.property⟩⟩)
    (S : Over B) :
    ((markedMapReindexSlice sY m P σ hP).app ⟨op S⟩).toFunctor.IsEquivalence := by
  rw [markedMapReindexSlice_app]
  let F := markedMapReindexSliceApp sY m P σ hP ⟨op S⟩
  let G := markedMapReindexSliceApp sY m P σ.symm hPInv ⟨op S⟩
  have cancelReindex
      (τ ρ : Equiv.Perm (Fin m))
      (hτ : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ)
        (η : (markedMapSlicePseudofunctor sY m).obj T),
        P.prop T η → P.prop T ⟨⟨η.of.obj.reindex τ.toEmbedding, η.of.property⟩⟩)
      (hρ : ∀ (T : LocallyDiscrete (Over B)ᵒᵖ)
        (η : (markedMapSlicePseudofunctor sY m).obj T),
        P.prop T η → P.prop T ⟨⟨η.of.obj.reindex ρ.toEmbedding, η.of.property⟩⟩)
      (h : ∀ i, τ (ρ i) = i) :
      (markedMapReindexSliceApp sY m P τ hτ ⟨op S⟩ ⋙
        markedMapReindexSliceApp sY m P ρ hρ ⟨op S⟩) ≅ 𝟭 _ := by
    let e (η : P.fullsubcategory.obj ⟨op S⟩) :
        ((markedMapReindexSliceApp sY m P τ hτ ⟨op S⟩ ⋙
          markedMapReindexSliceApp sY m P ρ hρ ⟨op S⟩).obj η) ≅ η := by
      refine ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
        (TauCeti.AlgebraicGeometry.PrestableMap.isoMk
          (TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk (Iso.refl _)
            (Category.id_comp _) ?_) ?_)))
      · intro i
        change η.obj.of.obj.curve.marking (τ (ρ i)) ≫ 𝟙 _ = η.obj.of.obj.curve.marking i
        rw [Category.comp_id, h]
      · erw [TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk_hom_hom]
        exact Category.id_comp _
    have hCurve (η : P.fullsubcategory.obj ⟨op S⟩) :
        (e η).hom.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
      dsimp only [e]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve,
        TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk_hom_hom]
      rfl
    refine NatIso.ofComponents e (fun {x y} φ => ?_)
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
    apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
    change ((markedMapReindexSliceApp sY m P ρ hρ ⟨op S⟩).map
      ((markedMapReindexSliceApp sY m P τ hτ ⟨op S⟩).map φ)).hom.iso.hom.hom.curve.hom ≫
        (e y).hom.hom.iso.hom.hom.curve.hom =
      (e x).hom.hom.iso.hom.hom.curve.hom ≫ φ.hom.iso.hom.hom.curve.hom
    erw [markedMapReindexSliceApp_map_curve_hom, markedMapReindexSliceApp_map_curve_hom,
      hCurve, hCurve]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact (CategoryTheory.Equivalence.mk F G (cancelReindex σ σ.symm hP hPInv σ.apply_symm_apply).symm
    (cancelReindex σ.symm σ hPInv hP σ.symm_apply_apply)).isEquivalence_functor

/-- When `σ` is the identity permutation, every fibre functor of `markedMapReindexSlice` is
strictly the identity functor. -/
theorem markedMapReindexSlice_app_eq_id
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (hσ : σ = Equiv.refl (Fin m))
    (S : Over B) :
    ((markedMapReindexSlice sY m P σ hP).app ⟨op S⟩).toFunctor = 𝟭 _ := by
  subst hσ
  rw [markedMapReindexSlice_app]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {_ _} _ => ?_)
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
  apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
  all_goals rfl

/-- When `σ` is the identity permutation, `markedMapReindexSlice` is coherently isomorphic to
the identity strong transformation. -/
def markedMapReindexSlice_iso_id
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (hσ : σ = Equiv.refl (Fin m)) :
    markedMapReindexSlice sY m P σ hP ≅ Pseudofunctor.StrongTrans.id P.fullsubcategory := by
  subst hσ
  refine Pseudofunctor.StrongTrans.isoMk
    (fun S => Cat.Hom.isoMk (NatIso.ofComponents (fun η => Iso.refl η) (fun {_ _} φ => by
      apply ObjectProperty.hom_ext
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
      apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)))
    (fun {S T} f => by
      apply Cat.Hom₂.ext
      ext η
      change 𝟙 _ ≫ ((𝟙 P.fullsubcategory : P.fullsubcategory ⟶ P.fullsubcategory).naturality
          f).hom.toNatTrans.app η =
        (markedMapReindexSliceNatObj sY m P (Equiv.refl (Fin m)) hP f η).hom ≫
          (P.fullsubcategory.map f).toFunctor.map (𝟙 _)
      erw [Pseudofunctor.StrongTrans.id_naturality_hom_app, CategoryTheory.Functor.map_id]
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      apply ObjectProperty.hom_ext
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
      apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
      exact (markedMapReindexSliceNatObj_hom_curve_hom sY m P (Equiv.refl (Fin m)) hP f η).symm)

end HodgeAtoms.Stack
