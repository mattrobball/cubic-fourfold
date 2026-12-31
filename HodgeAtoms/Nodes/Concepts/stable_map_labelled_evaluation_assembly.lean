module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_discrete
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe s t w v

/-- Transport along an equality of a category with itself is the identity on
objects. -/
theorem eqToHom_cat_obj {C : Type t} [Category.{w} C] (e : Cat.of C = Cat.of C) (x : C) :
    (eqToHom e).toFunctor.obj x = x := by
  have he : e = rfl := Subsingleton.elim _ _
  rw [he]
  rfl

/-- Transport along an equality of categories is the identity up to heterogeneous
equality. -/
theorem eqToHom_obj_heq {C₁ C₂ : Cat.{v, t}} (e : C₁ = C₂) (x : C₁) :
    HEq ((eqToHom e).toFunctor.obj x) x := by
  subst e
  simp

/-- The marked evaluation gives the unique strong transformation from a restricted
marked-map action to the discrete pseudofunctor of labelled points of the target. -/
theorem labelledEvaluation_restrict {S : Scheme.{s}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U g).obj X))
    (i : Fin n) :
    ∃! ev : (restrictMarkedMapCoherentAction (TargetPresheafAction.ofModObj T Y) n P hP).action ⟶
        (schemeActionPoints T Y ⋙ discreteCat.{s, s + 1}).toPseudofunctor',
      ∀ (k : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))))
        (x : (restrictMarkedMapCoherentAction (TargetPresheafAction.ofModObj T Y) n P hP).action.obj k),
        ((ev.app k).toFunctor.obj x).down.as = markedMapMark n i x.obj := by
  obtain ⟨ev, hev, huniq⟩ := existsUnique_strongTrans_discrete.{s, s + 1}
    (M := (restrictMarkedMapCoherentAction (TargetPresheafAction.ofModObj T Y) n P hP).action)
    (P := schemeActionPoints T Y)
    (fun k x => markedMapMark n i x.obj)
    (by
      intro k x x' φ
      exact markedMapMark_eq_of_hom n i φ.hom)
    (by
      intro a b f x
      have hobjmap : (((restrictMarkedMapCoherentAction
            (TargetPresheafAction.ofModObj T Y) n P hP).action.map f).toFunctor.obj x).obj =
          (markedMapActPull (TargetPresheafAction.ofModObj T Y) n f.as).obj x.obj := rfl
      show markedMapMark n i
          (((restrictMarkedMapCoherentAction (TargetPresheafAction.ofModObj T Y) n P hP).action.map f).toFunctor.obj x).obj =
        (schemeActionPoints T Y).map f.as (markedMapMark n i x.obj)
      rw [hobjmap, markedMapActPull_eq]
      show markedMapMark n i ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n
          b.as.base.unop ((yonedaGrp.obj T).singleObjFiber f.as)).obj
        ((markedMapPull Y.hom n f.as.base.unop).obj x.obj)) =
        (schemeActionPoints T Y).map f.as (markedMapMark n i x.obj)
      have h1 := markedMapMark_postcompAct T Y n b.as.base.unop
        ((yonedaGrp.obj T).singleObjFiber f.as)
        ((markedMapPull Y.hom n f.as.base.unop).obj x.obj) i
      rw [h1]
      have hmap : ∀ q : a.as.base.unop ⟶ Y, (schemeActionPoints T Y).map f.as q =
          (show b.as.base.unop ⟶ T.X from f.as.fiber) • (f.as.base.unop ≫ q) := fun q => rfl
      rw [hmap]
      simp only [markedMapMark_pull n i f.as.base.unop x.obj]
      rw [Functor.singleObjFiber_def])
  exact ⟨ev, hev, huniq⟩

/-- The marked evaluation gives the unique strong transformation from the coherent
postcomposition action on degree-`β` stable maps to the discrete pseudofunctor of
labelled points of the target, in the form over test families. -/
theorem labelledEvaluation_degree (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃! ev : (degreeStableMapCoherentAction Y T hT n β).action ⟶
        (schemeActionPoints T Y.over ⋙ discreteCat.{0, 1}).toPseudofunctor',
      ∀ (U : Over (Spec (CommRingCat.of ℂ)))
        (x : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩),
        ((ev.app (((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.obj
          ((eqToHom (congrArg
            (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj ⟨op U⟩)
            (degreeStableMapCoherentAction Y T hT n β).restrict.symm)).toFunctor.obj x)).down.as =
          degreeEvaluationOver Y n β U i x := by
  letI := degreeStableMapProperty_isClosed Y n β
  obtain ⟨ev, hev, huniq⟩ := labelledEvaluation_restrict T Y.over n
    (degreeStableMapProperty Y n β)
    (fun U g ξ hξ =>
      degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
        (torus_postcomp_preserves_degree Y T hT n β U g ξ
          (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hξ))
        ((isStableMap_postcomp_iff ξ.of.obj
          ((TargetPresheafAction.ofModObj T Y.over).act U g).hom
          ((TargetPresheafAction.ofModObj T Y.over).act_snd U g)).2
          (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hξ))) i
  refine ⟨ev, ?_, ?_⟩
  · intro U x
    have h1 := hev (((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)
      ((eqToHom (congrArg
        (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj ⟨op U⟩)
        (degreeStableMapCoherentAction Y T hT n β).restrict.symm)).toFunctor.obj x)
    have hval : ((eqToHom (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj ⟨op U⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm)).toFunctor.obj x).obj =
        x.obj := by
      have h := eqToHom_cat_obj
        (C := (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩)
        (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj ⟨op U⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm) x
      exact congrArg (fun y => y.obj) h
    rw [h1, hval]
    exact (degreeEvaluationOver_eq_markedMapMark Y n β U i x).symm
  · intro ev' hev'
    apply huniq
    intro k x
    have hx' := hev' k.as.base.unop
      ((eqToHom (congrArg
        (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
          P.obj ⟨op k.as.base.unop⟩)
        (degreeStableMapCoherentAction Y T hT n β).restrict.symm).symm).toFunctor.obj x)
    have hξ' : ((eqToHom (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
            P.obj ⟨op k.as.base.unop⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm)).toFunctor.obj
        ((eqToHom (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
            P.obj ⟨op k.as.base.unop⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm).symm).toFunctor.obj x)) = x :=
      eq_of_heq ((eqToHom_obj_heq _ _).trans (eqToHom_obj_heq _ x))
    have hval' : ((eqToHom (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
            P.obj ⟨op k.as.base.unop⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm)).toFunctor.obj
        ((eqToHom (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
            P.obj ⟨op k.as.base.unop⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm).symm).toFunctor.obj x)).obj =
        ((eqToHom (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
            P.obj ⟨op k.as.base.unop⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm).symm).toFunctor.obj x).obj := by
      have h := eqToHom_cat_obj
        (C := (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op k.as.base.unop⟩)
        (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
            P.obj ⟨op k.as.base.unop⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm)
        ((eqToHom (congrArg
          (fun P : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1} =>
            P.obj ⟨op k.as.base.unop⟩)
          (degreeStableMapCoherentAction Y T hT n β).restrict.symm).symm).toFunctor.obj x)
      exact congrArg (fun y => y.obj) h
    rw [← hξ']
    exact hx'.trans ((degreeEvaluationOver_eq_markedMapMark Y n β k.as.base.unop i _).trans
      (congrArg (markedMapMark n i) hval'.symm))

end HodgeAtoms
