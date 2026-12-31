module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.compare

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- The forgetful maps from the homotopy fixed stages to the stack form a pseudococone whose
legs evaluate fixed objects at the identity label. -/
@[blueprint "torus_fixed_forget_cocone"]
theorem torusFixedForgetCocone_exists (X : FppfSliceStack S)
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
      ∃ h, ((diagram.obj ⟨i⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h)
    (h_refine : ∀ {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S),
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
              (ShrinkHoms.equivalence _).functor).toCatHom))
    (h_refine_naturality : ∀ {i j : TorusReparametrizations T} (a : i ⟶ j) {V U : Over S}
      (f : V ⟶ U),
      ∃ h, ((diagram.map ⟨a⟩).hom.naturality ⟨f.op⟩).hom = eqToHom h)
    (h_refine_id : ∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((diagram.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩) = eqToHom h)
    (h_refine_comp : ∀ {i j k : TorusReparametrizations T} (a : i ⟶ j) (b : j ⟶ k)
      (U : Over S),
      ∃ h, ((diagram.mapComp ⟨a⟩ ⟨b⟩).hom.hom.as.app ⟨op U⟩) = eqToHom h) :
    ∃ forget : BicategoricalCocone diagram X,
    (∀ {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S),
      ∃ h, ((forget.compare a).hom.hom.as.app ⟨op U⟩) = eqToHom h) ∧
    (∀ (i : TorusReparametrizations T) (U : Over S),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙ ((forget.leg i).hom.app ⟨op U⟩).toFunctor ⋙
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
      HEq (((forget.leg i).hom.naturality ⟨f.op⟩).inv.toNatTrans.app x)
        (((HomotopyFixedFiber.inclusion i.overTarget A U).obj y).map
          (fixedLabelPullback i.presheaf f)).fiber) := by
  obtain ⟨leg, hev, hnat⟩ := torusFixedForgetLegs_exists X A diagram h_fiber_eq h_restrict
    h_restrict_id h_restrict_comp
  obtain ⟨forget, hleg, hcmp⟩ := torusFixedForgetCompare_exists X A diagram h_fiber_eq h_restrict
    h_restrict_id h_restrict_comp h_refine h_refine_naturality h_refine_id h_refine_comp leg hev hnat
  refine ⟨forget, hcmp, ?_, ?_⟩
  · intro i U
    rw [hleg i]
    exact hev i U
  · intro i V U f x
    rw [hleg i]
    exact hnat i f x

end HodgeAtoms
