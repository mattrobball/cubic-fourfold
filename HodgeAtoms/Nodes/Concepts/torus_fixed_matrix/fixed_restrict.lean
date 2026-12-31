module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

section
variable {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
  (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)

/-- Being a homotopy fixed object is independent of the way a restriction is composed. -/
theorem torusFixed_essImage_comp {W W' W'' : Over S} (r : W'' ⟶ W') (p : W' ⟶ W)
    (q : W'' ⟶ W) (hq : r ≫ p = q) (x : X.val.obj ⟨op W⟩) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A W'').essImage
        ((X.val.map q.op.toLoc).toFunctor.obj x) ↔
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A W'').essImage
        ((X.val.map r.op.toLoc).toFunctor.obj ((X.val.map p.op.toLoc).toFunctor.obj x)) := by
  subst hq
  let e := (Cat.Hom.toNatIso (X.val.mapComp p.op.toLoc r.op.toLoc)).app x
  exact ⟨fun h => Functor.essImage.ofIso e h, fun h => Functor.essImage.ofIso e.symm h⟩

include D in
/-- Restrictions of homotopy fixed objects are homotopy fixed objects. -/
theorem torusFixed_essImage_map {W W' : Over S} (r : W' ⟶ W) (x : X.val.obj ⟨op W⟩)
    (hx : (HomotopyFixedFiber.evaluateToFiber i.overTarget A W).essImage x) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A W').essImage
      ((X.val.map r.op.toLoc).toFunctor.obj x) := by
  rw [← D.forget_essImage] at hx ⊢
  obtain ⟨y, ⟨e⟩⟩ := hx
  let α := (D.forget.leg i).hom
  exact ⟨_, ⟨(Cat.Hom.toNatIso (α.naturality r.op.toLoc)).app y ≪≫
    (X.val.map r.op.toLoc).toFunctor.mapIso e⟩⟩

include D in
/-- Being a homotopy fixed object passes to a further restriction, written along the composite. -/
theorem torusFixed_essImage_precomp {V V' W : Scheme.{u}} (b : W ⟶ S) (r : V' ⟶ V) (a : V ⟶ W)
    (x : X.val.obj ⟨op (Over.mk b)⟩)
    (h : (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (a ≫ b))).essImage
      ((X.val.map (Over.homMk a : Over.mk (a ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x)) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk ((r ≫ a) ≫ b))).essImage
      ((X.val.map (Over.homMk (r ≫ a) :
        Over.mk ((r ≫ a) ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x) := by
  let ρ : Over.mk ((r ≫ a) ≫ b) ⟶ Over.mk (a ≫ b) := Over.homMk r (Category.assoc _ _ _).symm
  exact (torusFixed_essImage_comp i ρ (Over.homMk a : Over.mk (a ≫ b) ⟶ Over.mk b)
    (Over.homMk (r ≫ a) : Over.mk ((r ≫ a) ≫ b) ⟶ Over.mk b) (Over.OverMorphism.ext rfl) x).mpr
      (torusFixed_essImage_map D i ρ _ h)

include D in
/-- A restriction along a composite which is a homotopy fixed object is one when it is made in two
steps. -/
theorem torusFixed_essImage_steps {V V' W : Scheme.{u}} (b : W ⟶ S) (r : V' ⟶ V) (a : V ⟶ W)
    (c : V' ⟶ W) (hc : r ≫ a = c) (x : X.val.obj ⟨op (Over.mk b)⟩)
    (h : (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (c ≫ b))).essImage
      ((X.val.map (Over.homMk c : Over.mk (c ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x)) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (r ≫ a ≫ b))).essImage
      ((X.val.map (Over.homMk r : Over.mk (r ≫ a ≫ b) ⟶ Over.mk (a ≫ b)).op.toLoc).toFunctor.obj
        ((X.val.map (Over.homMk a : Over.mk (a ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x)) := by
  subst hc
  let ρ : Over.mk (r ≫ a ≫ b) ⟶ Over.mk ((r ≫ a) ≫ b) :=
    Over.homMk (𝟙 V') ((Category.id_comp _).trans (Category.assoc _ _ _))
  let q : Over.mk ((r ≫ a) ≫ b) ⟶ Over.mk b := Over.homMk (r ≫ a)
  have h1 := (torusFixed_essImage_comp i ρ q _ rfl x).mpr (torusFixed_essImage_map D i ρ _ h)
  exact (torusFixed_essImage_comp i (Over.homMk r : Over.mk (r ≫ a ≫ b) ⟶ Over.mk (a ≫ b))
    (Over.homMk a : Over.mk (a ≫ b) ⟶ Over.mk b) (ρ ≫ q)
      (Over.OverMorphism.ext (Category.id_comp _).symm) x).mp h1

end

end HodgeAtoms
