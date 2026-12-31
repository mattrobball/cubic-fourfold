module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act_api2.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v







/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/

/-- Restrict a `TargetPresheafAction` of `yonedaGrp.obj T` to any pullback- and action-closed
full subcategory `P` of `markedMapSlicePseudofunctor`, producing a `StrictSliceGroupAction`. -/
def restrictMarkedMapStrictSliceAction {S : Scheme.{u}} (T : Grp (Over S))
    (Y : Over S) (A : TargetPresheafAction Y.hom (yonedaGrp.obj T)) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X)) :
    StrictSliceGroupAction T P.fullsubcategory := by
  have hFullHomEq : ∀ {U : Over S}
      {a₁ a₂ b₁ b₂ : P.fullsubcategory.obj ⟨op U⟩}
      (ha : a₁ = a₂) (hb : b₂ = b₁) (φ : a₁ ⟶ b₁) (ψ : a₂ ⟶ b₂),
      HEq φ.hom.iso.hom.hom.curve ψ.hom.iso.hom.hom.curve →
      φ = eqToHom ha ≫ ψ ≫ eqToHom hb := by
    intro U a₁ a₂ b₁ b₂ ha hb φ ψ h
    subst ha; subst hb
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    apply ObjectProperty.hom_ext
    apply Core.hom_ext; apply ObjectProperty.hom_ext; apply PrestableMap.hom_ext
    exact eq_of_heq h
  let act (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) :
      P.fullsubcategory.obj ⟨op U⟩ ⥤ P.fullsubcategory.obj ⟨op U⟩ :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ markedMapPostcompAct A n U g)
      (fun ξ => hP U g ξ.obj ξ.property)
  have hpull : ∀ {U' U : Over S} (a : U' ⟶ U)
      (g : (yonedaGrp.obj T).obj (op U)),
      act U g ⋙ (P.fullsubcategory.map a.op.toLoc).toFunctor =
        (P.fullsubcategory.map a.op.toLoc).toFunctor ⋙
          act U' ((yonedaGrp.obj T).map a.op g) := by
    intro U' U a g
    refine CategoryTheory.Functor.ext (h_obj := fun ξ => ?_) (h_map := fun ξ ξ' φ => ?_)
    · apply ObjectProperty.FullSubcategory.ext
      exact congrArg (fun H => H.obj ξ.obj) (markedMapPostcompAct_pullback A n a g)
    · exact hFullHomEq _ _ _ _ (by
        have h1 : ∀ {X X' : MarkedMapObject Y.hom U.hom n} (ψ : X ⟶ X'),
            ((markedMapPull Y.hom n a).map
              ((markedMapPostcompAct A n U g).map ψ)).iso.hom.hom.curve =
            PointedPrestableFamily.pullbackMap a.left ψ.iso.hom.hom.curve := by
          intro X X' ψ
          simp only [markedMapPull, markedMapPostcompAct,
            Functor.comp_map, Functor.core_map_iso_hom, ObjectProperty.lift_map,
            ObjectProperty.ι_map, PrestableMap.pullbackFunctor_map]
          dsimp only [PrestableMap.postcompFunctor]
          exact PrestableMap.pullbackMap_curve _ _
        have h2 : ∀ {X X' : MarkedMapObject Y.hom U.hom n} (ψ : X ⟶ X'),
            ((markedMapPostcompAct A n U' ((yonedaGrp.obj T).map a.op g)).map
              ((markedMapPull Y.hom n a).map ψ)).iso.hom.hom.curve =
            PointedPrestableFamily.pullbackMap a.left ψ.iso.hom.hom.curve := by
          intro X X' ψ
          simp only [markedMapPull, markedMapPostcompAct,
            Functor.comp_map, Functor.core_map_iso_hom, ObjectProperty.lift_map,
            ObjectProperty.ι_map, PrestableMap.pullbackFunctor_map]
          dsimp only [PrestableMap.postcompFunctor]
          exact PrestableMap.pullbackMap_curve _ _
        exact heq_of_eq ((h1 φ.hom).trans (h2 φ.hom).symm))
  have h_one : ∀ (U : Over S), act U 1 = 𝟭 (P.fullsubcategory.obj ⟨op U⟩) := fun U => by
    refine CategoryTheory.Functor.ext (h_obj := fun ξ => ?_) (h_map := fun ξ ξ' φ => ?_)
    · apply ObjectProperty.FullSubcategory.ext
      exact congrArg (fun H => H.obj ξ.obj) (markedMapPostcompAct_one A n U)
    · exact hFullHomEq _ _ _ _ HEq.rfl
  have h_mul : ∀ (U : Over S) (g₁ g₂ : (yonedaGrp.obj T).obj (op U)),
      act U (g₁ * g₂) = act U g₂ ⋙ act U g₁ := fun U g₁ g₂ => by
    refine CategoryTheory.Functor.ext (h_obj := fun ξ => ?_) (h_map := fun ξ ξ' φ => ?_)
    · apply ObjectProperty.FullSubcategory.ext
      exact congrArg (fun H => H.obj ξ.obj) (markedMapPostcompAct_mul A n U g₁ g₂)
    · exact hFullHomEq _ _ _ _ HEq.rfl
  exact
    { fiberAction := fun U =>
        { V := P.fullsubcategory.obj ⟨op U⟩
          ρ :=
            { toFun := fun g => End.of (Cat.Hom.ofFunctor (act U g))
              map_one' := End.ext (Cat.Hom.ext (h_one U))
              map_mul' := fun g₁ g₂ => End.ext (Cat.Hom.ext (h_mul U g₁ g₂)) } }
      fiberAction_V := fun _ => rfl
      act_pull := hpull
      act_mapId := fun U g ξ => by
        have hEqId : (P.fullsubcategory.map (𝟙 ⟨op U⟩)).toFunctor.obj ((act U g).obj ξ) =
            (act U g).obj ((P.fullsubcategory.map (𝟙 ⟨op U⟩)).toFunctor.obj ξ) := by
          have h := congrArg (fun H => H.obj ξ) (hpull (𝟙 U) g)
          have h1 : (yonedaGrp.obj T).map (𝟙 U).op g = g := by simp
          rw [h1] at h
          exact h
        have h := hFullHomEq rfl hEqId
          ((act U g).map ((P.fullsubcategory.mapId ⟨op U⟩).inv.toNatTrans.app ξ))
          ((P.fullsubcategory.mapId ⟨op U⟩).inv.toNatTrans.app ((act U g).obj ξ))
          (by
            have hL :
                ((act U g).map ((P.fullsubcategory.mapId ⟨op U⟩).inv.toNatTrans.app
                  ξ)).hom.iso.hom.hom.curve =
                  ξ.obj.of.obj.curve.pullbackIdIso.inv := by
              change ((markedMapPullId Y.hom n U).inv.app ξ.obj).iso.hom.hom.curve = _
              exact PrestableMap.isoMk_inv_curve _ _
            have hR :
                ((P.fullsubcategory.mapId ⟨op U⟩).inv.toNatTrans.app
                  ((act U g).obj ξ)).hom.iso.hom.hom.curve =
                  ξ.obj.of.obj.curve.pullbackIdIso.inv := by
              change ((markedMapPullId Y.hom n U).inv.app
                ((markedMapPostcompAct A n U g).obj ξ.obj)).iso.hom.hom.curve = _
              exact PrestableMap.isoMk_inv_curve _ _
            exact heq_of_eq (hL.trans hR.symm))
        rw [eqToHom_refl, Category.id_comp] at h
        exact h
      mapComp_coherence := fun {U'' U' U} a b g ξ => by
        apply hFullHomEq
        have hL :
            ((act U'' ((yonedaGrp.obj T).map (b ≫ a).op g)).map
              ((P.fullsubcategory.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app
                ξ)).hom.iso.hom.hom.curve =
              (ξ.obj.of.obj.curve.pullbackCompIso a.left b.left).hom := by
          change ((markedMapPullComp Y.hom n a b).inv.app ξ.obj).iso.hom.hom.curve = _
          exact PrestableMap.isoMk_inv_curve _ _
        have hR :
            ((P.fullsubcategory.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app
              ((act U g).obj ξ)).hom.iso.hom.hom.curve =
              (ξ.obj.of.obj.curve.pullbackCompIso a.left b.left).hom := by
          change ((markedMapPullComp Y.hom n a b).inv.app
            ((markedMapPostcompAct A n U g).obj ξ.obj)).iso.hom.hom.curve = _
          exact PrestableMap.isoMk_inv_curve _ _
        exact heq_of_eq (hL.trans hR.symm) }


















end HodgeAtoms
