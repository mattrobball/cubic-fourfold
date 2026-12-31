module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_cocone
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.torusFixedFiberCat
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}



/-- The refinement diagram of homotopy fixed stacks, with its forgetful cocone. -/
@[blueprint "torus_fixed_diagram"]
structure TorusFixedDiagram (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) where
  diagram : LocallyDiscrete (TorusReparametrizations T) ⥤ᵖ FppfSliceStack S
  fiber_eq (i : TorusReparametrizations T) (U : Over S) :
    (diagram.obj ⟨i⟩).val.obj ⟨op U⟩ = torusFixedFiberCat X A i U
  restrict (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U) :
    letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
    HEq ((diagram.obj ⟨i⟩).val.map ⟨f.op⟩)
      (((ShrinkHoms.equivalence _).inverse ⋙
        HomotopyFixedFiber.restrict i.overTarget (𝟙 _) i.overTarget
          (Category.id_comp _) A f ⋙ (ShrinkHoms.equivalence _).functor).toCatHom)
  restrict_id (i : TorusReparametrizations T) (U : Over S) :
    ∃ h, ((diagram.obj ⟨i⟩).val.mapId ⟨op U⟩).hom = eqToHom h
  restrict_comp (i : TorusReparametrizations T) {W V U : Over S}
      (f : V ⟶ U) (g : W ⟶ V) :
    ∃ h, ((diagram.obj ⟨i⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h
  refine {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S) :
    letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    letI : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    HEq ((diagram.map ⟨a⟩).hom.app ⟨op U⟩)
      (((ShrinkHoms.equivalence _).inverse ⋙
        HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a) j.overTarget
          (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
            (ShrinkHoms.equivalence _).functor).toCatHom)
  refine_naturality {i j : TorusReparametrizations T} (a : i ⟶ j) {V U : Over S}
      (f : V ⟶ U) :
    ∃ h, ((diagram.map ⟨a⟩).hom.naturality ⟨f.op⟩).hom = eqToHom h
  refine_id (i : TorusReparametrizations T) (U : Over S) :
    ∃ h, ((diagram.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩) = eqToHom h
  refine_comp {i j k : TorusReparametrizations T} (a : i ⟶ j) (b : j ⟶ k)
      (U : Over S) :
    ∃ h, ((diagram.mapComp ⟨a⟩ ⟨b⟩).hom.hom.as.app ⟨op U⟩) = eqToHom h
  forget : BicategoricalCocone diagram X
  forget_compare {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S) :
    ∃ h, ((forget.compare a).hom.hom.as.app ⟨op U⟩) = eqToHom h
  evaluate (i : TorusReparametrizations T) (U : Over S) :
    letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    (eqToHom (fiber_eq i U).symm).toFunctor ⋙ ((forget.leg i).hom.app ⟨op U⟩).toFunctor ⋙
      actionFiberInclusion A U = (ShrinkHoms.equivalence _).inverse ⋙
        HomotopyFixedFiber.evaluate i.overTarget A U
  evaluate_naturality (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U)
      (x : (diagram.obj ⟨i⟩).val.obj ⟨op U⟩) :
    letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    let y : HomotopyFixedFiber i.overTarget A U :=
      (ShrinkHoms.equivalence _).inverse.obj ((eqToHom (fiber_eq i U)).toFunctor.obj x)
    HEq (((forget.leg i).hom.naturality ⟨f.op⟩).inv.toNatTrans.app x)
      (((HomotopyFixedFiber.inclusion i.overTarget A U).obj y).map
        (fixedLabelPullback i.presheaf f)).fiber

end HodgeAtoms
