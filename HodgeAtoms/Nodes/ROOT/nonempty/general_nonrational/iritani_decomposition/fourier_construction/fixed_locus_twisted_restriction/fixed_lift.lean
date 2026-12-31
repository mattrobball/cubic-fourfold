module

public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.fixed_labels_def.api
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import TauCeti.CategoryTheory.Discrete.Basic
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

theorem bigJFixed_discrete_section {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (φ : C ⥤ D) (V : D ⥤ Type) (u : ∀ x, V.obj (φ.obj x))
    (hu : ∀ {x y} (m : x ⟶ y), V.map (φ.map m) (u x) = u y) :
    let P := (V ⋙ discreteCat.{0,1}).toPseudofunctor'
    ∃ J : C ⥤ P.Grothendieck, J ⋙ Pseudofunctor.Grothendieck.forget P = φ ∧
      ∀ x, J.obj x = ⟨φ.obj x, ⟨⟨u x⟩⟩⟩ := by
  intro P
  let J : C ⥤ P.Grothendieck :=
    { obj := fun x => ⟨φ.obj x, ⟨⟨u x⟩⟩⟩
      map := fun m => { base := φ.map m, fiber := ⟨hu m⟩ }
      map_id := fun x => by
        refine Pseudofunctor.Grothendieck.Hom.ext _ _ (φ.map_id x) ?_
        exact uliftDiscrete_hom_subsingleton _ _
      map_comp := fun m n => by
        refine Pseudofunctor.Grothendieck.Hom.ext _ _ (φ.map_comp m n) ?_
        exact uliftDiscrete_hom_subsingleton _ _ }
  exact ⟨J,rfl,fun _ => rfl⟩

theorem bigJFixed_fixed_labels {S : Scheme.{0}} (G : Grp (Over S))
    {H : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (σ : H ⟶ yonedaGrp.obj G)
    (Y : Over S) [ModObj G.X Y]
    (R : Over S) (y : R ⟶ Y)
    (hy : ∀ (L : Over S) (r : L ⟶ R) (g : L ⟶ G.X), g • (r ≫ y) = r ≫ y) :
    let P := (schemeActionPoints G Y ⋙ discreteCat.{0,1}).toPseudofunctor'
    ∃ J : FixedLabels H R ⥤ P.Grothendieck,
      J ⋙ Pseudofunctor.Grothendieck.forget P = fixedLabelsToAction σ R ∧
      J.obj (fixedLabelIdentity H R) =
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op R), ⟨⟨y⟩⟩⟩ := by
  intro P
  let φ := Grothendieck.pre (deloopedPresheaf H) (Over.forget R).op ⋙
    Grothendieck.map (Functor.whiskerRight σ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  let u : ∀ x : FixedLabels H R, (schemeActionPoints G Y).obj (φ.obj x) :=
    fun x => x.base.unop.hom ≫ y
  have hu {x z : FixedLabels H R} (m : x ⟶ z) :
      (schemeActionPoints G Y).map (φ.map m) (u x) = u z := by
    change (show z.base.unop.left ⟶ G.X from (φ.map m).fiber) •
        (m.base.unop.left ≫ (x.base.unop.hom ≫ y)) = z.base.unop.hom ≫ y
    rw [← Category.assoc, Over.w m.base.unop]
    exact hy _ _ _
  obtain ⟨J,hJ,hobj⟩ := bigJFixed_discrete_section φ (schemeActionPoints G Y) u hu
  refine ⟨J,hJ.trans (fixedLabelsToAction_def σ R).symm,?_⟩
  · rw [hobj, fixedLabelIdentity_def]
    let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op R)
    change (⟨q, ⟨⟨𝟙 R ≫ y⟩⟩⟩ : P.Grothendieck) = _
    rw [Category.id_comp]

/-- Lift a fixed family along a componentwise equivalence to the action on
a scheme. Evaluation recovers the specified family, including its label. -/
theorem bigJFixed_fixed_lift {S : Scheme.{0}} (G : Grp (Over S))
    {H : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (σ : H ⟶ yonedaGrp.obj G)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Y : Over S) [ModObj G.X Y]
    (e : A.action ⟶ (schemeActionPoints G Y ⋙ discreteCat.{0,1}).toPseudofunctor')
    (he : ∀ a, (e.app a).toFunctor.IsEquivalence)
    (R : Over S) (y : R ⟶ Y)
    (hy : ∀ (L : Over S) (r : L ⟶ R) (g : L ⟶ G.X), g • (r ≫ y) = r ≫ y) :
    ∃ w : HomotopyFixedFiber σ A R,
      (Pseudofunctor.Grothendieck.map e).obj ((HomotopyFixedFiber.evaluate σ A R).obj w) =
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op R), ⟨⟨y⟩⟩⟩ := by
  let P := (schemeActionPoints G Y ⋙ discreteCat.{0,1}).toPseudofunctor'
  obtain ⟨J,hJ,hj⟩ := bigJFixed_fixed_labels G σ Y R y hy
  let : ∀ a, (e.app a).toFunctor.IsEquivalence := he
  let E := e.equivalenceOfIsEquivalence
  let M := J ⋙ Pseudofunctor.Grothendieck.map E.inv
  have hm : M ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction σ R := by
    exact hJ
  refine ⟨HomotopyFixedFiber.mk σ A R M hm,?_⟩
  rw [HomotopyFixedFiber.evaluate_eq_inclusion_comp]
  change (Pseudofunctor.Grothendieck.map e).obj
    (((HomotopyFixedFiber.inclusion σ A R).obj _).obj (fixedLabelIdentity H R)) = _
  rw [HomotopyFixedFiber.inclusion_obj_mk]
  let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op R)
  unfold M
  rw [Functor.comp_obj, hj]
  have h : (e.app ⟨q⟩).toFunctor.IsEquivalence := he _
  have thin {a b : ULift.{1} (Discrete (R ⟶ Y))} (f : a ⟶ b) : a = b := IsDiscrete.eq_of_hom f
  exact congrArg (fun w : P.obj ⟨q⟩ => (⟨q,w⟩ : P.Grothendieck))
    (thin ((e.app ⟨q⟩).toFunctor.asEquivalence.counitIso.hom.app ⟨⟨y⟩⟩))

end HodgeAtoms
