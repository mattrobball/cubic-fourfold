module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}

/-- The equivariant postcomposition 2-morphism is postcomposition on each component. -/
lemma coherentEquivariantMapsFunctorMap_def (α : A.action ⟶ B.action) :
    coherentEquivariantMapsFunctorMap G α =
      { app := fun Q => (coherentEquivariantMapsPostcomp G α Q.unop).toCatHom
        naturality := fun {Q Q'} a => by
          apply Cat.Hom.ext
          apply eq_of_comp_fiberInclusion
          rfl } := by
  rfl

/-- The component functor of equivariant postcomposition is postcomposition. -/
theorem coherentEquivariantMapsFunctorMap_app_toFunctor (α : A.action ⟶ B.action)
    (Q : (Mod (Over S) G.X)ᵒᵖ) :
    ((coherentEquivariantMapsFunctorMap G α).app Q).toFunctor =
      coherentEquivariantMapsPostcomp G α Q.unop := by
  rw [coherentEquivariantMapsFunctorMap_def]
  rfl

end HodgeAtoms.Stack

section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
  {C : CoherentGroupPresheafAction (yonedaGrp.obj G) K}

/-- Component formula for `coherentEquivariantMapsFunctorMap`. -/
theorem coherentEquivariantMapsFunctorMap_app (α : A.action ⟶ B.action)
    (Q : (Mod (Over S) G.X)ᵒᵖ) :
    (coherentEquivariantMapsFunctorMap G α).app Q =
      (coherentEquivariantMapsPostcomp G α Q.unop).toCatHom := by
  rfl

/-- `coherentEquivariantMapsFunctorMap` is functorial under composition of equivariant maps. -/
theorem coherentEquivariantMapsFunctorMap_comp
    (j : A.action ⟶ B.action) (i : B.action ⟶ C.action) :
    coherentEquivariantMapsFunctorMap G j ≫ coherentEquivariantMapsFunctorMap G i =
      coherentEquivariantMapsFunctorMap G (j ≫ i) := by
  ext Q
  apply eq_of_comp_fiberInclusion
  have hmap : Pseudofunctor.Grothendieck.map j ⋙ Pseudofunctor.Grothendieck.map i =
      Pseudofunctor.Grothendieck.map (j ≫ i) := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) (fun x y f => ?_)
    apply heq_of_eq
    apply Pseudofunctor.Grothendieck.Hom.ext
    · change eqToHom rfl ≫
          ((i.naturality f.base.toLoc).inv.toNatTrans.app ((j.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
            (i.app ⟨y.base⟩).toFunctor.map
              ((j.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
                (j.app ⟨y.base⟩).toFunctor.map f.fiber)) =
        ((j ≫ i).naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
          ((j ≫ i).app ⟨y.base⟩).toFunctor.map f.fiber
      simp only [eqToHom_refl, Category.id_comp, Functor.map_comp]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.Hom₂.id_app, Cat.Hom₂.id_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      erw [Category.id_comp, Category.comp_id, Category.assoc, Category.comp_id]; rfl
    · rfl
  change (coherentEquivariantMapsPostcomp G j Q.unop ⋙
      coherentEquivariantMapsPostcomp G i Q.unop) ⋙ Functor.Fiber.fiberInclusion =
    coherentEquivariantMapsPostcomp G (j ≫ i) Q.unop ⋙ Functor.Fiber.fiberInclusion
  have hj : coherentEquivariantMapsPostcomp G j Q.unop ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙
        (Functor.whiskeringRight (SchemeActionLabels G Q.unop) _ _).obj
          (Pseudofunctor.Grothendieck.map j) := rfl
  have hi : coherentEquivariantMapsPostcomp G i Q.unop ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙
        (Functor.whiskeringRight (SchemeActionLabels G Q.unop) _ _).obj
          (Pseudofunctor.Grothendieck.map i) := rfl
  have hji : coherentEquivariantMapsPostcomp G (j ≫ i) Q.unop ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙
        (Functor.whiskeringRight (SchemeActionLabels G Q.unop) _ _).obj
          (Pseudofunctor.Grothendieck.map (j ≫ i)) := rfl
  calc (coherentEquivariantMapsPostcomp G j Q.unop ⋙
          coherentEquivariantMapsPostcomp G i Q.unop) ⋙ Functor.Fiber.fiberInclusion
      = coherentEquivariantMapsPostcomp G j Q.unop ⋙
          (coherentEquivariantMapsPostcomp G i Q.unop ⋙ Functor.Fiber.fiberInclusion) :=
        Functor.assoc _ _ _
    _ = (coherentEquivariantMapsPostcomp G j Q.unop ⋙ Functor.Fiber.fiberInclusion) ⋙
          (Functor.whiskeringRight (SchemeActionLabels G Q.unop) _ _).obj
            (Pseudofunctor.Grothendieck.map i) := by rw [hi]; rfl
    _ = Functor.Fiber.fiberInclusion ⋙
          ((Functor.whiskeringRight (SchemeActionLabels G Q.unop) _ _).obj
              (Pseudofunctor.Grothendieck.map j) ⋙
            (Functor.whiskeringRight (SchemeActionLabels G Q.unop) _ _).obj
              (Pseudofunctor.Grothendieck.map i)) := by rw [hj]; rfl
    _ = Functor.Fiber.fiberInclusion ⋙
          (Functor.whiskeringRight (SchemeActionLabels G Q.unop) _ _).obj
            (Pseudofunctor.Grothendieck.map j ⋙ Pseudofunctor.Grothendieck.map i) := rfl
    _ = coherentEquivariantMapsPostcomp G (j ≫ i) Q.unop ⋙ Functor.Fiber.fiberInclusion := by
        rw [hmap, hji]

/-- Evaluating a postcomposed equivariant map at a section applies the underlying slice map. -/
theorem coherentEquivariantMap_at_totalMap (α : A.action ⟶ B.action)
    (y : StackActionQuotientTotal G A) (U : Over S)
    (s : U ⟶ ((torsorTotalSpace G).obj y.base).X) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let α_slice : F ⟶ H := A.restrict ▸ B.restrict ▸ J.whiskerLeft α
    coherentEquivariantMap_at G B ((torsorTotalSpace G).obj ((stackActionQuotientTotalMap G α).obj y).base)
      U s ((stackActionQuotientTotalMap G α).obj y).fiber =
      (α_slice.app ⟨op U⟩).toFunctor.obj
        (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base) U s y.fiber) := by
  intro J α_slice
  rcases A with ⟨aAct, hA⟩
  rcases B with ⟨bAct, hB⟩
  subst hA; subst hB
  dsimp only [coherentEquivariantMap_at, α_slice]
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let p : SchemeActionLabels G ((torsorTotalSpace G).obj y.base) := ⟨b, ⟨⟨s⟩⟩⟩
  have he : (y.fiber.val.obj p).base = b := CategoryTheory.Functor.congr_obj y.fiber.property p
  have hgen : ∀ (a : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))
      (xf : aAct.obj ⟨a⟩) (hx : a = b),
      (eqToHom (congrArg (fun c => bAct.obj ⟨c⟩) hx)).toFunctor.obj
        ((α.app ⟨a⟩).toFunctor.obj xf) =
      (α.app ⟨b⟩).toFunctor.obj
        ((eqToHom (congrArg (fun c => aAct.obj ⟨c⟩) hx)).toFunctor.obj xf) := by
    rintro a xf rfl
    rfl
  exact hgen (y.fiber.val.obj p).base (y.fiber.val.obj p).fiber he

end HodgeAtoms.Stack

end
