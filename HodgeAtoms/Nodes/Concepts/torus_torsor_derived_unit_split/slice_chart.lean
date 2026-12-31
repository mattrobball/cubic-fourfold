module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_injective
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_pull_hom
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- When the source point lives over the base, only the source needs an
iterated pullback comparison. Keep the evaluation on each test point. -/
theorem exists_chart_isos_of_slice {C : Type u} [Category.{v} C] {S U W : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v,w}) (r : U ⟶ S) (π : W ⟶ U)
    (a : F.obj ⟨op (Over.mk (𝟙 S))⟩) (b : F.obj ⟨op (Over.mk r)⟩)
    (hF : ∀ (Y : LocallyDiscrete (Over S)ᵒᵖ) {x y : F.obj Y} (m : x ⟶ y), IsIso m) :
    let R : Over.mk r ⟶ Over.mk (𝟙 S) := Over.homMk r (Category.comp_id r)
    ∀ E : yoneda.obj (Over.mk π) ≅ (Over.iteratedSliceBackward (Over.mk r)).op ⋙
        F.presheafHom ((F.map R.op.toLoc).toFunctor.obj a) b,
    let Q {T : C} (q : T ⟶ U) : Over.mk (q ≫ r) ⟶ Over.mk r := Over.homMk q rfl
    let P {T : C} (q : T ⟶ U) (p : T ⟶ S) (h : q ≫ r = p) :
        Over.mk (q ≫ r) ⟶ Over.mk (𝟙 S) := Over.homMk p ((Category.comp_id p).trans h.symm)
    let M {T : C} (q : T ⟶ U) (p : T ⟶ S) (h : q ≫ r = p) (x : Over.mk q ⟶ Over.mk π) :=
      lam (F := F) (x₁ := a) (x₂ := b) (P q p h) (Q q)
        ((F.mapComp' R.op.toLoc (Q q).op.toLoc (P q p h).op.toLoc
          (congrArg (fun g => Quiver.Hom.toLoc (Quiver.Hom.op g))
            (show Q q ≫ R = P q p h from Over.OverMorphism.ext h))).hom.toNatTrans.app a ≫
          E.hom.app (op (Over.mk q)) x)
    ∃ i : ∀ {T : C} (x : T ⟶ W),
      ((sliceExtension F).map (x ≫ (π ≫ r)).op.toLoc).toFunctor.obj
        (SliceExtension.mk (𝟙 S) a) ≅
      ((sliceExtension F).map (x ≫ π).op.toLoc).toFunctor.obj (SliceExtension.mk r b),
      (∀ {T : C} (x : T ⟶ W), (i x).hom =
        M (x ≫ π) (x ≫ (π ≫ r)) (Category.assoc _ _ _) (Over.homMk x rfl)) ∧
      (∀ {T : C} (x y : T ⟶ W), x ≫ (π ≫ r) = y ≫ (π ≫ r) → x ≫ π = y ≫ π →
        HEq (i x).hom (i y).hom → x = y) ∧
      (∀ {T : C} (p : T ⟶ S) (q : T ⟶ U)
        (m : ((sliceExtension F).map p.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ⟶
             ((sliceExtension F).map q.op.toLoc).toFunctor.obj (SliceExtension.mk r b)),
        ∃ (x : T ⟶ W) (_ : x ≫ (π ≫ r) = p) (_ : x ≫ π = q), HEq (i x).hom m) ∧
      ∀ {T T' : C} (s : T' ⟶ T) (x : T ⟶ W),
        pullHom (F := sliceExtension F) (i x).hom s ((s ≫ x) ≫ (π ≫ r)) ((s ≫ x) ≫ π)
          (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm = (i (s ≫ x)).hom := by
  intro R E Q P M
  have bij {T : C} (q : T ⟶ U) (p : T ⟶ S) (h : q ≫ r = p) :
      Function.Bijective (M q p h) := by
    have ev := (isIso_iff_bijective (E.hom.app (op (Over.mk q)))).1 inferInstance
    let j := (Cat.Hom.toNatIso (F.mapComp' R.op.toLoc (Q q).op.toLoc (P q p h).op.toLoc
      (by subst p; rfl))).app a
    have hl : Function.Bijective (lam (F := F) (x₁ := a) (x₂ := b) (P q p h) (Q q)) :=
      ⟨fun _ _ hh => lamG_injective _ _ hh, fun m => ⟨_, lamG_unlam _ _ m⟩⟩
    have hc : Function.Bijective (fun m : (F.map (Q q).op.toLoc).toFunctor.obj
        ((F.map R.op.toLoc).toFunctor.obj a) ⟶ (F.map (Q q).op.toLoc).toFunctor.obj b =>
        j.hom ≫ m) := by
      refine ⟨fun _ _ he => (cancel_epi j.hom).1 he, fun m => ⟨j.inv ≫ m, ?_⟩⟩
      exact j.hom_inv_id_assoc m
    exact hl.comp (hc.comp ev)
  have heq {T : C} {q q' : T ⟶ U} {p p' : T ⟶ S} (h : q ≫ r = p) (h' : q' ≫ r = p')
      (x : Over.mk q ⟶ Over.mk π) (y : Over.mk q' ⟶ Over.mk π) (hq : q = q') :
      HEq (M q p h x) (M q' p' h' y) ↔ x.left = y.left := by
    subst q' p p'
    exact ⟨fun hh => congrArg CommaMorphism.left ((bij _ _ rfl).1 (eq_of_heq hh)),
      fun hh => (congrArg _ (Over.OverMorphism.ext hh : x = y)).heq⟩
  have ilam {T : C} (q : T ⟶ U) (p : T ⟶ S) (h : q ≫ r = p)
      (m : (F.map (P q p h).op.toLoc).toFunctor.obj a ⟶
        (F.map (Q q).op.toLoc).toFunctor.obj b) :
      IsIso (lam (F := F) (x₁ := a) (x₂ := b) (P q p h) (Q q) m) := by
    unfold lam
    have := hF _ m
    infer_instance
  have hi {T : C} (x : T ⟶ W) : IsIso
      (M (x ≫ π) (x ≫ (π ≫ r)) (Category.assoc _ _ _) (Over.homMk x rfl)) :=
    ilam _ _ (Category.assoc x π r) _
  refine ⟨fun x => @asIso _ _ _ _ _ (hi x), fun _ => rfl, ?_, ?_, ?_⟩
  · intro T x y _ hq hm
    exact (heq (Category.assoc x π r) (Category.assoc y π r)
      (Over.homMk x rfl) (Over.homMk y rfl) hq).1 hm
  · intro T p q m
    have hp : p ≫ 𝟙 S = q ≫ r := SliceExtension.g_eq_of_hom m
    have h : q ≫ r = p := hp.symm.trans (Category.comp_id _)
    obtain ⟨x, hx⟩ := (bij q p h).2 m
    have hq : x.left ≫ π = q := Over.w x
    refine ⟨x.left, by rw [← Category.assoc, hq, h], hq, ?_⟩
    exact ((heq (Category.assoc x.left π r) h (Over.homMk x.left rfl) x hq).2 rfl).trans hx.heq
  · intro T T' s x
    let q := x ≫ π
    let q' := (s ≫ x) ≫ π
    let p := x ≫ (π ≫ r)
    let p' := (s ≫ x) ≫ (π ≫ r)
    have h : q ≫ r = p := Category.assoc _ _ _
    have h' : q' ≫ r = p' := Category.assoc _ _ _
    let k : Over.mk q' ⟶ Over.mk q := Over.homMk s (Category.assoc s x π).symm
    let g := ((Over.iteratedSliceBackward (Over.mk r)).map k).left
    have hq : g ≫ Q q = Q q' := Over.OverMorphism.ext (Category.assoc s x π).symm
    have hp : g ≫ P q p h = P q' p' h' :=
      Over.OverMorphism.ext (Category.assoc s x (π ≫ r)).symm
    let m : (F.map (Q q).op.toLoc).toFunctor.obj ((F.map R.op.toLoc).toFunctor.obj a) ⟶
        (F.map (Q q).op.toLoc).toFunctor.obj b :=
      E.hom.app (op (Over.mk q)) (Over.homMk x rfl)
    have hm : pullHom (F := F) m g (Q q') (Q q') hq hq =
        E.hom.app (op (Over.mk q')) (Over.homMk (s ≫ x) rfl) :=
      (ConcreteCategory.congr_hom (E.hom.naturality k.op) (Over.homMk x rfl)).symm
    have hR : Q q ≫ R = P q p h := Over.OverMorphism.ext h
    let c := (F.mapComp' R.op.toLoc (Q q).op.toLoc (P q p h).op.toLoc
      (congrArg (fun f => Quiver.Hom.toLoc (Quiver.Hom.op f)) hR)).hom.toNatTrans.app a
    refine (lamG_pullHom (F := F) (P q p h) (Q q) (c ≫ m) g
      (P q' p' h') (Q q') hp hq).symm.trans ?_
    refine congrArg (lam (F := F) (P q' p' h') (Q q')) ?_
    exact (F.pullHom_comp c m g (P q' p' h') (Q q') (Q q') hp hq hq).trans
      (congrArg₂ (· ≫ ·) (F.pullHom_mapComp'_hom R a (Q q) (P q p h) hR g
        (Q q') (P q' p' h') hq hp) hm)

end HodgeAtoms.Stack
