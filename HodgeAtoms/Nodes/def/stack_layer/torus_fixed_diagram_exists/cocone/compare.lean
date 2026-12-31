module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.compare.strong_ext
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.refinement
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w z

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- The shrunk-category equivalence followed by its inverse is the identity. -/
private theorem compareShrinkFunctorInverse (D : Type*) [Category D] [LocallySmall.{u} D] :
    (ShrinkHoms.equivalence.{u} D).functor ⋙ (ShrinkHoms.equivalence D).inverse = 𝟭 D :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    simp only [Functor.comp_map, ShrinkHoms.equivalence, ShrinkHoms.functor, ShrinkHoms.inverse,
      Functor.id_map]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Equiv.symm_apply_apply _ f)

/-- Transporting along an equality of categories and back is the identity functor. -/
private theorem compareCatEqToHomSymmComp {C₁ C₂ : Cat.{u, u + 1}} (h : C₁ = C₂) :
    (eqToHom h.symm).toFunctor ⋙ (eqToHom h).toFunctor = 𝟭 C₂ := by
  subst h; rfl

/-- Legs given by evaluation at the identity label are compatible with the refinement maps
through identity comparison cells, forming a pseudococone. -/
@[blueprint "torus_fixed_forget_compare"]
theorem torusFixedForgetCompare_exists (X : FppfSliceStack S)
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
      ∃ h, ((diagram.mapComp ⟨a⟩ ⟨b⟩).hom.hom.as.app ⟨op U⟩) = eqToHom h)
    (leg : ∀ i : TorusReparametrizations T, diagram.obj ⟨i⟩ ⟶ X)
    (h_leg_evaluate : (∀ (i : TorusReparametrizations T) (U : Over S),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙ ((leg i).hom.app ⟨op U⟩).toFunctor ⋙
        actionFiberInclusion A U = (ShrinkHoms.equivalence _).inverse ⋙
          HomotopyFixedFiber.evaluate i.overTarget A U))
    (h_leg_naturality : (∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U)
      (x : (diagram.obj ⟨i⟩).val.obj ⟨op U⟩),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      let y : HomotopyFixedFiber i.overTarget A U :=
        (ShrinkHoms.equivalence _).inverse.obj ((eqToHom (h_fiber_eq i U)).toFunctor.obj x)
      HEq (((leg i).hom.naturality ⟨f.op⟩).inv.toNatTrans.app x)
        (((HomotopyFixedFiber.inclusion i.overTarget A U).obj y).map
          (fixedLabelPullback i.presheaf f)).fiber)) :
    ∃ forget : BicategoricalCocone diagram X, (∀ i, forget.leg i = leg i) ∧
    (∀ {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S),
      ∃ h, ((forget.compare a).hom.hom.as.app ⟨op U⟩) = eqToHom h) := by
  have hη : ∀ {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      ((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor =
        (eqToHom (h_fiber_eq i U)).toFunctor ⋙
          (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
          HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
            (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor ⋙
            (eqToHom (h_fiber_eq j U).symm).toFunctor := by
    intro i j a U
    letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    letI : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    have h := cat_eq_of_heq (h_fiber_eq i U) (h_fiber_eq j U) (h_refine a U)
    calc ((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor
        = (eqToHom (h_fiber_eq i U) ≫
            (((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
            HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
              j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
              (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor).toCatHom) ≫
            eqToHom (h_fiber_eq j U).symm).toFunctor :=
          congrArg CategoryTheory.Cat.Hom.toFunctor h
      _ = (eqToHom (h_fiber_eq i U)).toFunctor ⋙
            (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
            HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
              j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
            (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor ⋙
              (eqToHom (h_fiber_eq j U).symm).toFunctor := rfl
  have leg_app_eq : ∀ {i j : TorusReparametrizations T} (a : i ⟶ j) (U : Over S),
      ((diagram.map ⟨a⟩).hom.app ⟨op U⟩) ≫ ((leg j).hom.app ⟨op U⟩) =
        (leg i).hom.app ⟨op U⟩ := by
    intro i j a U
    letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    letI : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    have hEi : (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙
        (eqToHom (h_fiber_eq i U)).toFunctor = 𝟭 _ :=
      compareCatEqToHomSymmComp _
    have hEi' : (eqToHom (h_fiber_eq i U)).toFunctor ⋙
        (eqToHom (h_fiber_eq i U).symm).toFunctor = 𝟭 _ := by
      have h := compareCatEqToHomSymmComp (h_fiber_eq i U).symm
      exact h
    have hlegj := h_leg_evaluate j U
    have hlegi := h_leg_evaluate i U
    have hcan : (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙
          ((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor ⋙
          ((leg j).hom.app ⟨op U⟩).toFunctor =
        (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙
          ((leg i).hom.app ⟨op U⟩).toFunctor := by
      apply actionFiberInclusion_cancel A U
      erw [hη a U,
        Functor.assoc (eqToHom (h_fiber_eq i U)).toFunctor
          ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
            HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
              j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
            (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor ⋙
            (eqToHom (h_fiber_eq j U).symm).toFunctor)
          ((leg j).hom.app ⟨op U⟩).toFunctor,
        ← Functor.assoc (eqToHom (h_fiber_eq i U).symm).toFunctor
          (eqToHom (h_fiber_eq i U)).toFunctor
          (((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
            HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
              j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
            (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor ⋙
            (eqToHom (h_fiber_eq j U).symm).toFunctor) ⋙
            ((leg j).hom.app ⟨op U⟩).toFunctor),
        hEi, Functor.id_comp,
        Functor.assoc
          ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
            HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
              j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
            (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor ⋙
            (eqToHom (h_fiber_eq j U).symm).toFunctor)
          ((leg j).hom.app ⟨op U⟩).toFunctor (actionFiberInclusion A U),
        Functor.assoc
          (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse
          (HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U) ⋙
            ((ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor ⋙
              (eqToHom (h_fiber_eq j U).symm).toFunctor))
          (((leg j).hom.app ⟨op U⟩).toFunctor ⋙ actionFiberInclusion A U),
        Functor.assoc
          (HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U))
          ((ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor ⋙
            (eqToHom (h_fiber_eq j U).symm).toFunctor)
          (((leg j).hom.app ⟨op U⟩).toFunctor ⋙ actionFiberInclusion A U),
        Functor.assoc (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor
          (eqToHom (h_fiber_eq j U).symm).toFunctor
          (((leg j).hom.app ⟨op U⟩).toFunctor ⋙ actionFiberInclusion A U),
        hlegj,
        ← Functor.assoc
          (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor
          (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).inverse
          (HomotopyFixedFiber.evaluate j.overTarget A U),
        compareShrinkFunctorInverse, Functor.id_comp,
        HomotopyFixedFiber.restrict_comp_evaluate, ← hlegi,
        Functor.assoc (eqToHom (h_fiber_eq i U).symm).toFunctor
          ((leg i).hom.app ⟨op U⟩).toFunctor (actionFiberInclusion A U)]
    have hfun : ((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor ⋙
          ((leg j).hom.app ⟨op U⟩).toFunctor =
        ((leg i).hom.app ⟨op U⟩).toFunctor := by
      calc (((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor ⋙
            ((leg j).hom.app ⟨op U⟩).toFunctor)
          = 𝟭 _ ⋙ _ := (Functor.id_comp _).symm
        _ = ((eqToHom (h_fiber_eq i U)).toFunctor ⋙
              (eqToHom (h_fiber_eq i U).symm).toFunctor) ⋙ _ := by rw [hEi']
        _ = (eqToHom (h_fiber_eq i U)).toFunctor ⋙
              (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙ _ := Functor.assoc _ _ _
        _ = (eqToHom (h_fiber_eq i U)).toFunctor ⋙
              (eqToHom (h_fiber_eq i U).symm).toFunctor ⋙
              ((leg i).hom.app ⟨op U⟩).toFunctor := by rw [hcan]
        _ = ((eqToHom (h_fiber_eq i U)).toFunctor ⋙
              (eqToHom (h_fiber_eq i U).symm).toFunctor) ⋙
              ((leg i).hom.app ⟨op U⟩).toFunctor := (Functor.assoc _ _ _).symm
        _ = ((leg i).hom.app ⟨op U⟩).toFunctor := by rw [hEi', Functor.id_comp]
    have hcat := congrArg CategoryTheory.Functor.toCatHom hfun
    exact hcat
  have leg_nat_heq : ∀ {i j : TorusReparametrizations T} (a : i ⟶ j) {V U : Over S}
      (f : V ⟶ U) (x : (diagram.obj ⟨i⟩).val.obj ⟨op U⟩),
      HEq ((((diagram.map ⟨a⟩).hom ≫ (leg j).hom).naturality ⟨f.op⟩).inv.toNatTrans.app x)
        (((leg i).hom.naturality ⟨f.op⟩).inv.toNatTrans.app x) := by
    intro i j a V U f x
    letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    letI : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
      homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
    letI : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
      locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
    have hηobj : (eqToHom (h_fiber_eq j U)).toFunctor.obj
          (((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x) =
        (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor.obj
          ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).obj
            ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse.obj
              ((eqToHom (h_fiber_eq i U)).toFunctor.obj x))) := by
      rw [hη a U]
      simp only [Functor.comp_obj]
      have hcancel := Functor.congr_obj (compareCatEqToHomSymmComp (h_fiber_eq j U))
        ((ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor.obj
          ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
            j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).obj
            ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse.obj
              ((eqToHom (h_fiber_eq i U)).toFunctor.obj x))))
      have hcancel' : (eqToHom (h_fiber_eq j U)).toFunctor.obj
            ((eqToHom (h_fiber_eq j U).symm).toFunctor.obj
              ((ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor.obj
                ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
                  j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).obj
                  ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse.obj
                    ((eqToHom (h_fiber_eq i U)).toFunctor.obj x))))) =
          (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).functor.obj
            ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
              j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).obj
              ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse.obj
                ((eqToHom (h_fiber_eq i U)).toFunctor.obj x))) := hcancel
      exact hcancel'
    have hy' : (ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).inverse.obj
          ((eqToHom (h_fiber_eq j U)).toFunctor.obj
            (((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x)) =
        (HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
          j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).obj
          ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse.obj
            ((eqToHom (h_fiber_eq i U)).toFunctor.obj x)) := by
      rw [hηobj]
      have hcancel := Functor.congr_obj
        (compareShrinkFunctorInverse (HomotopyFixedFiber j.overTarget A U))
        ((HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
          j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).obj
          ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse.obj
            ((eqToHom (h_fiber_eq i U)).toFunctor.obj x)))
      simpa only [Functor.comp_obj, Functor.id_obj] using hcancel
    have hfiber : HEq
        (((HomotopyFixedFiber.inclusion j.overTarget A U).obj
          ((ShrinkHoms.equivalence (HomotopyFixedFiber j.overTarget A U)).inverse.obj
            ((eqToHom (h_fiber_eq j U)).toFunctor.obj
              (((diagram.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x)))).map
          (fixedLabelPullback j.presheaf f)).fiber
        (((HomotopyFixedFiber.inclusion i.overTarget A U).obj
          ((ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse.obj
            ((eqToHom (h_fiber_eq i U)).toFunctor.obj x))).map
          (fixedLabelPullback i.presheaf f)).fiber := by
      obtain ⟨e, e', he⟩ := changeFixedLabels_map_pullback (TorusReparametrizations.refine a) f
      rw [hy', HomotopyFixedFiber.inclusion_obj_restrict, Functor.comp_map, he,
        Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact groth_conj_fiber_heq _ _ _
    obtain ⟨hηnat, hhηnat⟩ := h_refine_naturality a f
    have hηinv : ∃ e, ((diagram.map ⟨a⟩).hom.naturality ⟨f.op⟩).inv.toNatTrans.app x =
        eqToHom e := by
      refine ⟨congrArg (fun F => F.toFunctor.obj x) hηnat.symm, ?_⟩
      have hIso : (diagram.map ⟨a⟩).hom.naturality ⟨f.op⟩ = eqToIso hηnat :=
        Iso.ext (by rw [eqToIso.hom]; exact hhηnat)
      rw [hIso]
      simp [eqToIso.inv]
    obtain ⟨eη, hηinv'⟩ := hηinv
    refine HEq.trans ?_
      (HEq.trans (h_leg_naturality j f _) (HEq.trans hfiber (h_leg_naturality i f x).symm))
    rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv] <;>
      try simp only [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_toFunctor,
        Functor.assoc]
    erw [CategoryTheory.Cat.Hom.toNatTrans_comp, CategoryTheory.Cat.Hom.toNatTrans_comp,
      CategoryTheory.Cat.Hom.toNatTrans_comp, CategoryTheory.Cat.Hom.toNatTrans_comp,
      NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      CategoryTheory.Cat.whiskerLeft_toNatTrans, CategoryTheory.Cat.whiskerRight_toNatTrans,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, hηinv', eqToHom_map]
    try erw [Bicategory.Strict.associator_eqToIso]
    try erw [Bicategory.Strict.associator_eqToIso]
    try erw [Bicategory.Strict.associator_eqToIso]
    try erw [eqToIso.hom]
    try erw [eqToIso.hom]
    try erw [eqToIso.hom]
    try erw [eqToIso.inv]
    try erw [CategoryTheory.Cat.Hom₂.toNatTrans]
    try erw [eqToHom_app]
    try erw [eqToHom_app]
    try erw [eqToHom_app]
    simp only [eqToHom_trans, eqToHom_trans_assoc, Category.comp_id, Category.id_comp]
    exact compareConjHEq _ _ _
    rw [CategoryTheory.Category.assoc, CategoryTheory.Cat.Hom.comp_toFunctor,
      CategoryTheory.Cat.Hom.comp_toFunctor]
    repeat rw [CategoryTheory.Category.assoc]
    rw [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Cat.Hom.comp_toFunctor]
    repeat (first | rw [CategoryTheory.Category.assoc] |
      rw [CategoryTheory.Cat.Hom.comp_toFunctor] | rw [← Functor.assoc])
  have leg_eq : ∀ {i j : TorusReparametrizations T} (a : i ⟶ j),
      diagram.map ⟨a⟩ ≫ leg j = leg i := by
    intro i j a
    apply Bicategory.InducedBicategory.hom_ext
    rw [Bicategory.InducedBicategory.bicategory_comp_hom]
    apply compareStrongTransExt
    · intro b
      obtain ⟨⟨U⟩⟩ := b
      rw [Pseudofunctor.StrongTrans.comp_app]
      exact leg_app_eq a U
    · intro c d f x
      obtain ⟨⟨U⟩⟩ := c
      obtain ⟨⟨V⟩⟩ := d
      obtain ⟨f⟩ := f
      exact leg_nat_heq a f.unop x
  refine ⟨⟨leg, (fun {i j} (a : i ⟶ j) => eqToIso (leg_eq a)), ?_, ?_⟩, fun i => rfl, ?_⟩
  · intro i
    apply Bicategory.InducedBicategory.hom₂_ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    rintro ⟨⟨U⟩⟩
    obtain ⟨h, hh⟩ := h_refine_id i U
    show ((eqToIso (leg_eq (𝟙 i))).hom.hom.as.app ⟨op U⟩) =
      (((diagram.mapId ⟨i⟩).hom.hom ▷ (leg i).hom) ≫
        (λ_ (leg i).hom).hom).as.app ⟨op U⟩
    erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.leftUnitor_hom_as_app, hh]
    try erw [Bicategory.Strict.leftUnitor_eqToIso]
    try erw [eqToIso.hom]
    try erw [eqToIso.hom]
    try erw [Bicategory.InducedBicategory.eqToHom_hom]
    try erw [modif_eqToHom_app]
    try erw [modif_eqToHom_app]
    try erw [Bicategory.eqToHom_whiskerRight]
    repeat (first | erw [eqToHom_trans] | erw [eqToHom_trans_assoc] |
      erw [Category.id_comp] | erw [Category.comp_id])
  · intro i j k f g
    apply Bicategory.InducedBicategory.hom₂_ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    rintro ⟨⟨U⟩⟩
    obtain ⟨h, hh⟩ := h_refine_comp f g U
    show ((eqToIso (leg_eq (f ≫ g))).hom.hom.as.app ⟨op U⟩) =
      (((diagram.mapComp ⟨f⟩ ⟨g⟩).hom.hom ▷ (leg k).hom) ≫
        (α_ (diagram.map ⟨f⟩).hom (diagram.map ⟨g⟩).hom (leg k).hom).hom ≫
        ((diagram.map ⟨f⟩).hom ◁ ((eqToIso (leg_eq g)).hom.hom)) ≫
        ((eqToIso (leg_eq f)).hom.hom)).as.app ⟨op U⟩
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom,
      Bicategory.InducedBicategory.eqToHom_hom, modif_eqToHom_app, hh]
    try erw [Bicategory.Strict.associator_eqToIso]
    try erw [eqToIso.hom]
    try erw [eqToIso.hom]
    try erw [eqToIso.hom]
    try erw [Bicategory.InducedBicategory.eqToHom_hom]
    try erw [modif_eqToHom_app]
    try erw [modif_eqToHom_app]
    try erw [modif_eqToHom_app]
    try erw [Bicategory.eqToHom_whiskerRight]
    try erw [Bicategory.whiskerLeft_eqToHom]
    repeat (first | erw [eqToHom_trans] | erw [eqToHom_trans_assoc] |
      erw [Category.id_comp] | erw [Category.comp_id])
  · intro i j a U
    have hmod : ((eqToIso (leg_eq a)).hom.hom.as.app ⟨op U⟩) =
        eqToHom (congrArg (fun t : Pseudofunctor.StrongTrans (diagram.obj ⟨i⟩).val X.val =>
          t.app ⟨op U⟩) (leg_eq a ▸ rfl)) := by
      simp only [eqToIso.hom, Bicategory.InducedBicategory.eqToHom_hom]
      exact modif_eqToHom_app _ _
    exact ⟨_, hmod⟩

end HodgeAtoms
