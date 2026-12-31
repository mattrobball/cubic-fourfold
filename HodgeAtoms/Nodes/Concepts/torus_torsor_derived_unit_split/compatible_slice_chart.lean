module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_iso
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_points
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.slice_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The chart comparison for a Cartesian lift into a slice extension can
be chosen to realize the given representing isomorphism on every point. -/
theorem exists_compatible_slice_chart {S U W : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) (r : U ⟶ S) (π : W ⟶ U)
    (a : F.obj ⟨op (Over.mk (𝟙 S))⟩) (b : F.obj ⟨op (Over.mk r)⟩)
    (hF : ∀ (Y : LocallyDiscrete (Over S)ᵒᵖ) {x y : F.obj Y} (m : x ⟶ y), IsIso m)
    {P Z : SchPseudofunctor.{u}} (z : Z ⟶ sliceExtension F)
    (e : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (q : P ⟶ Z) (v : (schemeStack U).toSchPseudofunctor ⟶ Z)
    (ha : SliceExtension.mk (F := F) (𝟙 S) a = (e.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
    (hb : SliceExtension.mk (F := F) r b = ((v ≫ z).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
    (L : P ⟶ twoFiberProduct.{u+1,u} z e)
    (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
    (hL : ∀ A : Scheme.{u}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence)
    (D : SpaceRep q v) :
    let R : Over.mk r ⟶ Over.mk (𝟙 S) := Over.homMk r (Category.comp_id r)
    ∀ E : yoneda.obj (Over.mk π) ≅ (Over.iteratedSliceBackward (Over.mk r)).op ⋙
        F.presheafHom ((F.map R.op.toLoc).toFunctor.obj a) b,
    let G := sliceExtension F
    ∃ (j : yoneda.obj W ≅ D.space)
      (l : ∀ {T : Scheme.{u}} (p : T ⟶ S),
        (G.map p.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ≅
          (e.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)
      (k : ∀ {T : Scheme.{u}} (t : T ⟶ U),
        (G.map t.op.toLoc).toFunctor.obj (SliceExtension.mk r b) ≅
          ((v ≫ z).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩),
      j.hom ≫ D.toBase = yoneda.map π ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ W),
        let A := op T
        let y := (D.equiv A).obj (show ULift.{u+1} (Discrete (D.space.obj A)) from
          ⟨⟨j.hom.app A x⟩⟩)
        let u₀ := (L.app ⟨A⟩).toFunctor.obj y.fst
        let t := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩)
        let p := x ≫ (π ≫ r)
        let w := x ≫ π
        let Q : Over.mk (w ≫ r) ⟶ Over.mk r := Over.homMk w rfl
        let H : Over.mk (w ≫ r) ⟶ Over.mk (𝟙 S) :=
          Over.homMk p ((Category.comp_id p).trans (Category.assoc x π r).symm)
        let c := (F.mapComp' R.op.toLoc Q.op.toLoc H.op.toLoc
          (congrArg (fun g => Quiver.Hom.toLoc (Quiver.Hom.op g))
            (show Q ≫ R = H from Over.OverMorphism.ext (Category.assoc x π r)))).hom.toNatTrans.app a
        let m := lam (F := F) (x₁ := a) (x₂ := b) H Q
          (c ≫ E.hom.app (op (Over.mk w)) (Over.homMk x rfl))
        ∃ i : (G.map p.op.toLoc).toFunctor.obj (SliceExtension.mk (𝟙 S) a) ≅
            (G.map w.op.toLoc).toFunctor.obj (SliceExtension.mk r b),
          i.hom = m ∧
          (⟨u₀.snd, y.snd, ((z.app ⟨A⟩).toFunctor.mapIso
            (y.iso.symm ≪≫ t.app y.fst) ≪≫ u₀.iso).symm⟩ :
            twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A) =
              ⟨⟨⟨p⟩⟩, ⟨⟨w⟩⟩, (l p).symm ≪≫ i ≪≫ k w⟩ := by
  intro R E G
  obtain ⟨i, hi, hinj, hsurj, hnat⟩ := exists_chart_isos_of_slice F r π a b hF E
  obtain ⟨l, k, hd, hn⟩ := exists_chart_points_of_pullback_isos e (v ≫ z)
    (SliceExtension.mk (𝟙 S) a) (SliceExtension.mk r b) ha hb (π ≫ r) π i hinj hsurj hnat
  let d (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W) : twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A :=
    ⟨⟨⟨x ≫ (π ≫ r)⟩⟩, ⟨⟨x ≫ π⟩⟩, (l (x ≫ (π ≫ r))).symm ≪≫ i x ≪≫ k (x ≫ π)⟩
  obtain ⟨j, hj, hpoint⟩ := exists_chart_iso_of_lift z e q v L θ hL D W π d hd hn
    (fun _ _ => rfl)
  exact ⟨j, l, k, hj, fun T x => ⟨i x, hi x, hpoint (op T) x⟩⟩

end HodgeAtoms.Stack
