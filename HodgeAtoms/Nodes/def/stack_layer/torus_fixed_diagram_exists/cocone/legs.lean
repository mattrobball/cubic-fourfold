module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram

import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.shrunk_leg

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- The forgetful functors from the homotopy fixed stages to the stack, given by evaluation at
the identity label, assemble into morphisms of stacks with naturality given by identity-label
transport. -/
@[blueprint "torus_fixed_forget_legs"]
theorem torusFixedForgetLegs_exists (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (diagram : LocallyDiscrete (TorusReparametrizations T) ⥤ᵖ FppfSliceStack S)
    (h_fiber_eq : ∀ (i : TorusReparametrizations T) (U : Over S),
      (diagram.obj ⟨i⟩).val.obj ⟨op U⟩ = torusFixedFiberCat X A i U)
    (h_restrict : ∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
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
            (Category.id_comp _) A f ⋙ (ShrinkHoms.equivalence _).functor).toCatHom))
    (h_restrict_id : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((diagram.obj ⟨i⟩).val.mapId ⟨op U⟩).hom = eqToHom h)
    (h_restrict_comp : ∀ (i : TorusReparametrizations T) {W V U : Over S}
      (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((diagram.obj ⟨i⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) :
    ∃ leg : ∀ i : TorusReparametrizations T, diagram.obj ⟨i⟩ ⟶ X,
    (∀ (i : TorusReparametrizations T) (U : Over S),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙ ((leg i).hom.app ⟨op U⟩).toFunctor ⋙
        actionFiberInclusion A U = (ShrinkHoms.equivalence _).inverse ⋙
          HomotopyFixedFiber.evaluate i.overTarget A U) ∧
    (∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U)
      (x : (diagram.obj ⟨i⟩).val.obj ⟨op U⟩),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      let y : HomotopyFixedFiber i.overTarget A U :=
        (ShrinkHoms.equivalence _).inverse.obj ((eqToHom (h_fiber_eq i U)).toFunctor.obj x)
      HEq (((leg i).hom.naturality ⟨f.op⟩).inv.toNatTrans.app x)
        (((HomotopyFixedFiber.inclusion i.overTarget A U).obj y).map
          (fixedLabelPullback i.presheaf f)).fiber) := by
  have hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.val.obj ⟨U⟩) := fun U => X.property.1 _
  have hf : ∀ (i : TorusReparametrizations T) (U : Over S),
      (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful := fun i U =>
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have hs : ∀ (i : TorusReparametrizations T) (U : Over S),
      LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) := fun i U =>
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  have key := fun i : TorusReparametrizations T =>
    shrunkStrongTrans_exists (F := (diagram.obj ⟨i⟩).val) (G := X.val)
      (D := fun U => HomotopyFixedFiber i.overTarget A U) (h_fiber_eq i)
      (fun f => HomotopyFixedFiber.restrict i.overTarget (𝟙 _) i.overTarget
        (Category.id_comp _) A f) (h_restrict i) (h_restrict_id i) (h_restrict_comp i)
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A)
      (HomotopyFixedFiber.evaluatePullbackIsoInv i.overTarget A)
      (HomotopyFixedFiber.evaluatePullbackIsoInv_id i.overTarget A)
      (HomotopyFixedFiber.evaluatePullbackIsoInv_comp i.overTarget A)
  choose s h₁ h₂ using key
  refine ⟨fun i => Bicategory.InducedBicategory.mkHom (s i), fun i U => ?_, fun i {V U} f x => ?_⟩
  · refine (congrArg (· ⋙ actionFiberInclusion A U) (h₁ i U)).trans ?_
    exact congrArg ((ShrinkHoms.equivalence _).inverse ⋙ ·)
      (HomotopyFixedFiber.evaluateToFiber_spec i.overTarget A U)
  · refine (h₂ i f x).trans ?_
    exact (heq_of_eq (HomotopyFixedFiber.evaluatePullbackIsoInv_inv_app i.overTarget A f _)).trans
      (HomotopyFixedFiber.evaluatePullbackTrans_spec i.overTarget A f _)

end HodgeAtoms
