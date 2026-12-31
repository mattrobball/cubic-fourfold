module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.TargetPresheafAction
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.CategoryTheory.Grothendieck.SingleObj
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

/-- Forget the map to `U` in the slice automorphism assigned to a section. -/
@[irreducible]
def act (A : TargetPresheafAction sY 𝒢) (U : Over S) (g : 𝒢.obj (op U)) :
    pullback sY U.hom ≅ pullback sY U.hom :=
  (Over.forget U.left).mapIso (actionAutOn (A.action U).val (A.action U).property g).asIso

/-- The target automorphism lies over the identity of `U`. -/
theorem act_snd (A : TargetPresheafAction sY 𝒢) (U : Over S) (g : 𝒢.obj (op U)) :
    (A.act U g).hom ≫ pullback.snd sY U.hom = pullback.snd sY U.hom := by
  unfold act
  exact Over.w (actionAutOn (A.action U).val (A.action U).property g).asIso.hom

/-- The identity section induces the identity target morphism. -/
theorem act_one (A : TargetPresheafAction sY 𝒢) (U : Over S) :
    (A.act U 1).hom = 𝟙 (pullback sY U.hom) := by
  unfold act
  rw [map_one] <;> rfl



end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}








/-- Functorial postcomposition action on the fiber groupoid `MarkedMapObject sY U.hom n`. -/
def markedMapPostcompAct (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (U : Over S) (g : 𝒢.obj (op U)) :
    MarkedMapObject sY U.hom n ⥤ MarkedMapObject sY U.hom n :=
  Functor.core (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ PrestableMap.postcompFunctor (n := n) (A.act U g).hom (A.act_snd U g))
    (fun F => F.property))





/-- Combined pullback and postcomposition functor on the Grothendieck category of `𝒢`. -/
def markedMapActPull (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    {a b : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)} (f : a ⟶ b) :
    MarkedMapObject sY a.base.unop.hom n ⥤ MarkedMapObject sY b.base.unop.hom n :=
  markedMapPull sY n f.base.unop ⋙ markedMapPostcompAct A n b.base.unop (𝒢.singleObjFiber f)

theorem markedMapActPull_map_curve (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    {a b : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
    (f : a ⟶ b) {X X' : MarkedMapObject sY a.base.unop.hom n} (φ : X ⟶ X') :
    ((markedMapActPull A n f).map φ).iso.hom.hom.curve =
      PointedPrestableFamily.pullbackMap f.base.unop.left φ.iso.hom.hom.curve := by
  simp only [markedMapActPull, markedMapPull, markedMapPostcompAct,
    Functor.comp_map, Functor.core_map_iso_hom, ObjectProperty.lift_map,
    ObjectProperty.ι_map, PrestableMap.pullbackFunctor_map]
  dsimp only [PrestableMap.postcompFunctor]
  exact PrestableMap.pullbackMap_curve _ _

/-- Unit comparison for `markedMapActPull`, using the same curve isomorphism as
`markedMapPullId`. -/
def markedMapActPullId (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (a : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) :
    markedMapActPull A n (𝟙 a) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X => Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk
      (F := ((markedMapActPull A n (𝟙 a)).obj X).of.obj)
      (G := X.of.obj)
      X.of.obj.curve.pullbackIdIso
      (by
        change X.of.obj.curve.pullbackIdIso.hom.hom ≫ X.of.obj.map =
          ((markedMapPull sY n (𝟙 a.base.unop)).obj X).of.obj.map ≫
            (A.act a.base.unop (𝒢.singleObjFiber (𝟙 a))).hom
        rw [𝒢.singleObjFiber_id, A.act_one, Category.comp_id]
        have hcurve : ((markedMapPullId sY n a.base.unop).hom.app X).iso.hom.hom.curve =
            X.of.obj.curve.pullbackIdIso.hom := by
          simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
          erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
        rw [← hcurve]
        exact ((markedMapPullId sY n a.base.unop).hom.app X).iso.hom.hom.hom_comp_map))))
    (by
      intro X X' φ
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply PrestableMap.hom_ext
      apply PointedPrestableFamily.hom_ext
      have hL :
          (((markedMapActPull A n (𝟙 a)).map φ).iso.hom.hom.curve) =
            PointedPrestableFamily.pullbackMap (𝟙 a.base.unop.left) φ.iso.hom.hom.curve :=
        markedMapActPull_map_curve A n (𝟙 a) φ
      simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom, Core.isoMk_hom_iso,
        ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, Functor.id_map]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve, PrestableMap.isoMk_hom_curve]
      change ((markedMapActPull A n (𝟙 a)).map φ).iso.hom.hom.curve.hom ≫ _ = _
      rw [hL]
      exact congrArg PointedPrestableFamily.Hom.hom
        (PointedPrestableFamily.pullbackIdIso_hom_naturality φ.iso.hom.hom.curve))















end ActionConstructions

end HodgeAtoms
