module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_evaluation_faithful
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.torusFixedFiberCat

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
  (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)

/-- Lifting through stage evaluation in the ambient stack is equivalent to lifting
in the fibre over the original structure map. -/
theorem TorusFixedDiagram.stage_lift_iff {U : Scheme.{u}} (b : U ⟶ S)
    (x : X.val.obj ⟨op (Over.mk b)⟩) :
    (∃ z, Nonempty (((D.stageToOriginalOver i).left.app ⟨op U⟩).toFunctor.obj z ≅
      (inclFibre (F := X.val) U b).obj x)) ↔
    ∃ y, Nonempty (((D.forget.leg i).hom.app ⟨op (Over.mk b)⟩).toFunctor.obj y ≅ x) := by
  let Y := D.diagram.obj ⟨i⟩
  let α := (stackUnderlying (Scheme.fppfTopology.over S)).map (D.forget.leg i)
  obtain ⟨e, he⟩ := StackOver.ofSliceMap_comparison Y.property.1 X.property.1
    Y.property.2 X.property.2 α
  have comp (g : U ⟶ S) (y : Y.val.obj ⟨op (Over.mk g)⟩) :
      Nonempty (((D.stageToOriginalOver i).left.app ⟨op U⟩).toFunctor.obj
          ((inclFibre (F := Y.val) U g).obj y) ≅
        (inclFibre (F := X.val) U g).obj
          (((D.forget.leg i).hom.app ⟨op (Over.mk g)⟩).toFunctor.obj y)) := by
    rw [D.stageToOriginalOver_eq]
    exact nonempty_inclFibre_iso_of_comparison Y.property.1 X.property.1
      Y.property.2 X.property.2 α _ e he U g y
  constructor
  · rintro ⟨z, ⟨a⟩⟩
    obtain ⟨g, y, hy⟩ : ∃ (g : U ⟶ S) (y : Y.val.obj ⟨op (Over.mk g)⟩),
        z = (inclFibre (F := Y.val) U g).obj y :=
      ⟨_, _, (SliceExtension.mk_eta (F := Y.val) z).symm⟩
    obtain ⟨c⟩ := comp g y
    rw [hy] at a
    have d := c.symm ≪≫ a
    obtain rfl : g = b := eq_of_inclFibre_iso d
    exact ⟨y, ⟨(inclFibre (F := X.val) U g).preimageIso d⟩⟩
  · rintro ⟨y, ⟨a⟩⟩
    obtain ⟨c⟩ := comp b y
    exact ⟨_, ⟨c ≪≫ (inclFibre (F := X.val) U b).mapIso a⟩⟩

/-- Extension of lifts on slice fibres for a single arrow gives extension for
the corresponding scheme tests of the ambient stack. -/
theorem TorusFixedDiagram.stage_lift_of_restriction {U V W : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U)
      (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (a : V ⟶ U) (j : W ⟶ V)
    (extend : ∀ (b : V ⟶ S) (x : X.val.obj ⟨op (Over.mk b)⟩),
      let q : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
      (∃ y, Nonempty (((D.forget.leg i).hom.app ⟨op (Over.mk (j ≫ b))⟩).toFunctor.obj y ≅
        (X.val.map q.op.toLoc).toFunctor.obj x)) →
      ∃ y, Nonempty (((D.forget.leg i).hom.app ⟨op (Over.mk b)⟩).toFunctor.obj y ≅ x))
    (h : ∃ z, Nonempty (((D.stageToOriginalOver i).left.app ⟨op W⟩).toFunctor.obj z ≅
      (t.app ⟨op W⟩).toFunctor.obj ⟨⟨j ≫ a⟩⟩)) :
    ∃ z, Nonempty (((D.stageToOriginalOver i).left.app ⟨op V⟩).toFunctor.obj z ≅
      (t.app ⟨op V⟩).toFunctor.obj ⟨⟨a⟩⟩) := by
  let o := (t.app ⟨op V⟩).toFunctor.obj ⟨⟨a⟩⟩
  obtain ⟨b, x, hx⟩ : ∃ (b : V ⟶ S) (x : X.val.obj ⟨op (Over.mk b)⟩),
      o = (inclFibre (F := X.val) V b).obj x :=
    ⟨_, _, (SliceExtension.mk_eta (F := X.val) o).symm⟩
  let q : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
  let G := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor
  have c : (t.app ⟨op W⟩).toFunctor.obj ⟨⟨j ≫ a⟩⟩ ≅
      (G.map j.op.toLoc).toFunctor.obj o :=
    (Cat.Hom.toNatIso (t.naturality j.op.toLoc)).app ⟨⟨a⟩⟩
  rw [hx] at c
  obtain ⟨z, ⟨e⟩⟩ := h
  change ∃ z, Nonempty (((D.stageToOriginalOver i).left.app ⟨op V⟩).toFunctor.obj z ≅ o)
  rw [hx, D.stage_lift_iff]
  apply extend b x
  apply (D.stage_lift_iff i (j ≫ b) _).mp
  exact ⟨z, ⟨e ≪≫ c ≪≫ eqToIso (Stack.pullObj_mk (F := X.val) (w₁ := b) q x).symm⟩⟩

/-- The diagram's forgetful functor has exactly the essential image of evaluation
of homotopy fixed objects, independently of the chosen shrinking of hom types. -/
theorem TorusFixedDiagram.forget_essImage (U : Over S) :
    ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor.essImage =
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A U).essImage := by
  have transport {C B E : Cat.{u, u + 1}} (h : C = B) (L : C ⥤ E) :
      L.essImage = ((eqToHom h.symm).toFunctor ⋙ L).essImage := by
    subst h
    rfl
  have := homotopyFixedFiber_evaluate_faithful i.overTarget A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate i.overTarget A U)
  let R := (ShrinkHoms.equivalence.{u} (HomotopyFixedFiber i.overTarget A U)).inverse
  have h : (eqToHom (D.fiber_eq i U).symm).toFunctor ⋙
      ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor =
      R ⋙ HomotopyFixedFiber.evaluateToFiber i.overTarget A U := by
    apply actionFiberInclusion_cancel A U
    exact (D.evaluate i U).trans
      (congrArg (R ⋙ ·) (HomotopyFixedFiber.evaluateToFiber_spec i.overTarget A U).symm)
  have hR : R.EssSurj := by unfold R; infer_instance
  exact (transport (E := X.val.obj ⟨op U⟩) (D.fiber_eq i U)
    ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor).trans
      ((congrArg Functor.essImage h).trans
        (@Functor.essImage_comp_of_essSurj _ _ _ _ _ _ R _ hR))

end HodgeAtoms
