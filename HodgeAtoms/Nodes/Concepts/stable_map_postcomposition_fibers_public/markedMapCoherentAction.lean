module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}



















private theorem cat_hom2_heq_of_markedMap_curve
    {U V : Over S} {n : ℕ}
    {F₁ F₂ G₁ G₂ : Cat.of (MarkedMapObject sY U.hom n) ⟶ Cat.of (MarkedMapObject sY V.hom n)}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂)
    (h : ∀ X : MarkedMapObject sY U.hom n,
      HEq (α.toNatTrans.app X).iso.hom.hom.curve (β.toNatTrans.app X).iso.hom.hom.curve) :
    HEq α β := by
  subst hF; subst hG
  refine heq_of_eq ?_
  apply Cat.Hom₂.ext
  ext X
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  exact eq_of_heq (h X)

private theorem eqToHom_comp_catHom2_curve
    {U V : Over S} {n : ℕ}
    {F G H : Cat.of (MarkedMapObject sY U.hom n) ⟶ Cat.of (MarkedMapObject sY V.hom n)}
    (e : F = G) (α : G ⟶ H) (X : MarkedMapObject sY U.hom n) :
    HEq (((eqToHom e ≫ α).toNatTrans.app X).iso.hom.hom.curve)
      ((α.toNatTrans.app X).iso.hom.hom.curve) := by
  subst e; simp



/-- Coherent left action of `𝒢` on `markedMapSlicePseudofunctor sY n` by postcomposition. -/
def markedMapCoherentAction (A : TargetPresheafAction sY 𝒢) (n : ℕ) :
    CoherentGroupPresheafAction 𝒢 (markedMapSlicePseudofunctor sY n) where
  action := markedMapActionPseudofunctor A n
  restrict := by
    have hobj : (𝒢.singleObjSection.toFunctor.toPseudofunctor.comp
        (markedMapActionPseudofunctor A n)).obj =
        (markedMapSlicePseudofunctor sY n).obj := by
      funext a
      rfl
    have hmap : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
        (markedMapActPull A n (𝒢.singleObjSection.toFunctor.map f.as)).toCatHom =
        (markedMapPull sY n f.as.unop).toCatHom := by
      intro a b f
      dsimp only [markedMapActPull]
      have hf : 𝒢.singleObjFiber (𝒢.singleObjSection.toFunctor.map f.as) = 1 :=
        𝒢.singleObjFiber_def _
      rw [hf, markedMapPostcompAct_one, Functor.comp_id]
    refine locallyDiscrete_pseudofunctor_ext hobj (fun f => heq_of_eq (hmap f))
      (fun a => ?_) (fun f g => ?_)
    · refine cat_hom2_heq_of_markedMap_curve (sY := sY) (hmap (𝟙 a)) rfl _ _ (fun X => ?_)
      have hL :
          HEq ((((𝒢.singleObjSection.toFunctor.toPseudofunctor.comp
              (markedMapActionPseudofunctor A n)).mapId a).hom.toNatTrans.app X).iso.hom.hom.curve)
            ((((markedMapActionPseudofunctor A n).mapId
              ⟨𝒢.singleObjSection.toFunctor.obj a.as⟩).hom.toNatTrans.app X).iso.hom.hom.curve) := by
        rw [functorToPseudofunctor_comp_mapId_hom]
        exact eqToHom_comp_catHom2_curve (sY := sY) _ _ X
      have hL' :
          (((markedMapActionPseudofunctor A n).mapId
              ⟨𝒢.singleObjSection.toFunctor.obj a.as⟩).hom.toNatTrans.app X).iso.hom.hom.curve =
            X.of.obj.curve.pullbackIdIso.hom := by
        change ((markedMapActPullId A n (𝒢.singleObjSection.toFunctor.obj a.as)).hom.app
          X).iso.hom.hom.curve = _
        simp only [markedMapActPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
        erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
      have hR :
          (((markedMapSlicePseudofunctor sY n).mapId a).hom.toNatTrans.app X).iso.hom.hom.curve =
            X.of.obj.curve.pullbackIdIso.hom := by
        change ((markedMapPullId sY n a.as.unop).hom.app X).iso.hom.hom.curve = _
        simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
        erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
      exact hL.trans (heq_of_eq (hL'.trans hR.symm))
    · refine cat_hom2_heq_of_markedMap_curve (sY := sY)
        (hmap (f ≫ g)) (congrArg₂ (· ≫ ·) (hmap f) (hmap g)) _ _ (fun X => ?_)
      have hL :
          HEq ((((𝒢.singleObjSection.toFunctor.toPseudofunctor.comp
              (markedMapActionPseudofunctor A n)).mapComp f g).hom.toNatTrans.app X).iso.hom.hom.curve)
            ((((markedMapActionPseudofunctor A n).mapComp
              ⟨𝒢.singleObjSection.toFunctor.map f.as⟩
              ⟨𝒢.singleObjSection.toFunctor.map g.as⟩).hom.toNatTrans.app X).iso.hom.hom.curve) := by
        rw [functorToPseudofunctor_comp_mapComp_hom]
        exact eqToHom_comp_catHom2_curve (sY := sY) _ _ X
      have hL' :
          (((markedMapActionPseudofunctor A n).mapComp
              ⟨𝒢.singleObjSection.toFunctor.map f.as⟩
              ⟨𝒢.singleObjSection.toFunctor.map g.as⟩).hom.toNatTrans.app X).iso.hom.hom.curve =
            (X.of.obj.curve.pullbackCompIso f.as.unop.left g.as.unop.left).inv := by
        change ((markedMapActPullComp A n (𝒢.singleObjSection.toFunctor.map f.as)
          (𝒢.singleObjSection.toFunctor.map g.as)).hom.app X).iso.hom.hom.curve = _
        simp only [markedMapActPullComp, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
        erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
        rfl
      have hR :
          (((markedMapSlicePseudofunctor sY n).mapComp f g).hom.toNatTrans.app X).iso.hom.hom.curve =
            (X.of.obj.curve.pullbackCompIso f.as.unop.left g.as.unop.left).inv := by
        change ((markedMapPullComp sY n f.as.unop g.as.unop).hom.app X).iso.hom.hom.curve = _
        simp only [markedMapPullComp, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
        erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
        rfl
      exact hL.trans (heq_of_eq (hL'.trans hR.symm))







end ActionConstructions

end HodgeAtoms
