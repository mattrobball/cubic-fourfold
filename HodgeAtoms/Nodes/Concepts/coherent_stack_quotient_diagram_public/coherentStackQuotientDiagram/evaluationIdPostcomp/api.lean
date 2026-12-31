module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcompGeneric
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u

/-- Label-dropping functor out of the Grothendieck category of the trivial action, written
directly on components so it matches `IsTorsorQuotientCoconeEvaluationId` syntactically. -/
private noncomputable abbrev forgetLabelsFunctor {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x :=
    (grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val).map_id x
  map_comp f g :=
    (grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val).map_comp f g

/-- The precomposition label-forgetting functor equals `forgetLabelsFunctor`. -/
private theorem grothendieckPrecomp_eq_forgetLabelsFunctor {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val = forgetLabelsFunctor G Z := by
  apply CategoryTheory.Functor.hext
  · intro x
    rfl
  · intro x y f
    exact HEq.rfl

/-- Abstract evaluation body using `stackActionQuotientTotalMap` and an opaque label-forgetting
functor `F`, over an abstract presentation functor. -/
private def evalTotalPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (F : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : Pstack ⟶ Z.val) : Prop :=
  let post := Pfun ⋙ stackActionQuotientTotalMap G c
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : Pstack.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : Pstack.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  ∃ χ : ∀ (t : Pstack.CoGrothendieck) (l : points t), z t ⟶ F.obj ((post.obj t).fiber.val.obj l),
    (∀ (t : Pstack.CoGrothendieck) (l : points t),
      let y := post.obj t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
    (∀ (t : Pstack.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ F.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    (∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      let v := (Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l
      reverse m ≫ χ t l ≫ F.map v = χ t' l')

/-- `IsTorsorQuotientCoconeEvaluationId` equals `evalTotalPred` with `grothendieckPrecomp`. -/
private theorem evalId_eq_evalTotalPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) :
    IsTorsorQuotientCoconeEvaluationId G X Z A c d =
      evalTotalPred G
        (stackActionQuotientSlicePresentation G X A).1
        (stackActionQuotientSlicePresentation G X A).2.val.functor
        (fun t => CategoryTheory.Functor.congr_obj
          (stackActionQuotientSlicePresentation G X A).2.property t)
        (grothendieckPrecomp
          (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
          Z.val)
        c d := by
  rw [grothendieckPrecomp_eq_forgetLabelsFunctor G Z]
  unfold IsTorsorQuotientCoconeEvaluationId evalTotalPred
  dsimp only

/-- Abstract version of `evalPostPred` parameterized by an opaque label-forgetting functor `F`. -/
private def evalGrothPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (F : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : Pstack ⟶ Z.val) : Prop :=
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : Pstack.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : Pstack.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  ∃ χ : ∀ (t : Pstack.CoGrothendieck) (l : points t),
      z t ⟶ F.obj ((Pseudofunctor.Grothendieck.map c).obj ((Pfun.obj t).fiber.val.obj l)),
    (∀ (t : Pstack.CoGrothendieck) (l : points t),
      let y := Pfun.obj t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
    (∀ (t : Pstack.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ F.map ((Pseudofunctor.Grothendieck.map c).map ((Pfun.obj t).fiber.val.map a)) =
        χ t l') ∧
    (∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
      let g := (Functor.Fiber.fiberInclusion.map (Pfun.map m).fiber).app l
      reverse m ≫ χ t l ≫ F.map ((Pseudofunctor.Grothendieck.map c).map g) = χ t' l')

/-- Forward transport from `evalTotalPred` to `evalGrothPred` for an opaque label-forgetting
functor `F` and abstract presentation functor `Pfun`. -/
private theorem evalGrothPred_of_evalTotalPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (F : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : Pstack ⟶ Z.val)
    (hd : evalTotalPred G Pstack Pfun hP F c d) :
    evalGrothPred G Pstack Pfun hP F c d := by
  let hobj (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)) :
      F.obj (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.obj l) =
        F.obj ((Pseudofunctor.Grothendieck.map c).obj ((Pfun.obj t).fiber.val.obj l)) :=
    congrArg F.obj (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
  obtain ⟨χ, hb, ha, hm⟩ := hd
  refine ⟨fun t l => χ t l ≫ eqToHom (hobj t l), ?_, ?_, ?_⟩
  · intro t l
    exact (groth_comp_eqToHom_base_heq (χ t l) (hobj t l)).trans (hb t l)
  · intro t l l' a
    have hmap := map_eqToHom_conj_of_heq F
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l')
      (totalMap_obj_fiber_map_heq G c (Pfun.obj t) a)
    exact comp_conj_eqToHom_fwd (χ t l) (χ t l')
      (F.map (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.map a))
      (F.map ((Pseudofunctor.Grothendieck.map c).map ((Pfun.obj t).fiber.val.map a)))
      (hobj t l) (hobj t l') hmap (ha t a)
  · intro t t' m l
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
    have hm_map := map_eqToHom_conj_of_heq F
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t') l')
      (totalMap_map_fiber_app_heq G c (Pfun.map m) l)
    exact morph_conj_eqToHom_fwd _ (χ t l) (χ t' l')
      (F.map ((Functor.Fiber.fiberInclusion.map
        ((stackActionQuotientTotalMap G c).map (Pfun.map m)).fiber).app l))
      (F.map ((Pseudofunctor.Grothendieck.map c).map
        ((Functor.Fiber.fiberInclusion.map (Pfun.map m).fiber).app l)))
      (hobj t l) (hobj t' l') hm_map (hm m l)

/-- Backward transport from `evalGrothPred` to `evalTotalPred` for an opaque label-forgetting
functor `F` and abstract presentation functor `Pfun`. -/
private theorem evalTotalPred_of_evalGrothPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (F : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : Pstack ⟶ Z.val)
    (hd : evalGrothPred G Pstack Pfun hP F c d) :
    evalTotalPred G Pstack Pfun hP F c d := by
  let hobj (t : Pstack.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)) :
      F.obj (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.obj l) =
        F.obj ((Pseudofunctor.Grothendieck.map c).obj ((Pfun.obj t).fiber.val.obj l)) :=
    congrArg F.obj (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
  obtain ⟨χ, hb, ha, hm⟩ := hd
  refine ⟨fun t l => χ t l ≫ eqToHom (hobj t l).symm, ?_, ?_, ?_⟩
  · intro t l
    exact (groth_comp_eqToHom_base_heq (χ t l) (hobj t l).symm).trans (hb t l)
  · intro t l l' a
    have hmap := map_eqToHom_conj_of_heq F
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l')
      (totalMap_obj_fiber_map_heq G c (Pfun.obj t) a)
    exact comp_conj_eqToHom_bwd (χ t l) (χ t l')
      (F.map (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.map a))
      (F.map ((Pseudofunctor.Grothendieck.map c).map ((Pfun.obj t).fiber.val.map a)))
      (hobj t l) (hobj t l') hmap (ha t a)
  · intro t t' m l
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
    have hm_map := map_eqToHom_conj_of_heq F
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t') l')
      (totalMap_map_fiber_app_heq G c (Pfun.map m) l)
    exact morph_conj_eqToHom_bwd _ (χ t l) (χ t' l')
      (F.map ((Functor.Fiber.fiberInclusion.map
        ((stackActionQuotientTotalMap G c).map (Pfun.map m)).fiber).app l))
      (F.map ((Pseudofunctor.Grothendieck.map c).map
        ((Functor.Fiber.fiberInclusion.map (Pfun.map m).fiber).app l)))
      (hobj t l) (hobj t' l') hm_map (hm m l)

/-- The evaluation predicate gives the label-forgetting formulation on the total category. -/
theorem evalPostPred_of_evaluationId {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val}
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d)
    :
    let P := stackActionQuotientSlicePresentation G X A
    evalPostPred G P.1 P.2.val.functor (fun t => Functor.congr_obj P.2.property t) c d := by
  let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
  let P := stackActionQuotientSlicePresentation G X A
  have h1 : evalTotalPred G P.1 P.2.val.functor (fun t => Functor.congr_obj P.2.property t)
      (grothendieckPrecomp K Z.val) c d := by
    rw [← evalId_eq_evalTotalPred G c d]
    exact hd
  have h2 : evalPostPred G P.1 P.2.val.functor (fun t => Functor.congr_obj P.2.property t) c d :=
    evalGrothPred_of_evalTotalPred G P.1 P.2.val.functor
      (fun t => Functor.congr_obj P.2.property t) (grothendieckPrecomp K Z.val) c d h1
  exact h2

/-- Postcomposing the target stack preserves the identity-action evaluation predicate. -/
theorem IsTorsorQuotientCoconeEvaluationId.postcomp {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z W : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {c' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) W.val).action}
    {d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val}
    (e : Z.val ⟶ W.val)
    (hη : c ≫ (CategoryTheory.Grothendieck.forget
      (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft e ≅ c')
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d) :
    IsTorsorQuotientCoconeEvaluationId G X W A c' (d ≫ e) := by
  let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
  let P := stackActionQuotientSlicePresentation G X A
  have h2 := evalPostPred_of_evaluationId G hd
  have h3 : evalPostPred G P.1 P.2.val.functor (fun t => Functor.congr_obj P.2.property t)
      c' (d ≫ e) :=
    evalPostPred_postcomp G P.1 P.2.val.functor
      (fun t => Functor.congr_obj P.2.property t) e hη h2
  have h4 : evalTotalPred G P.1 P.2.val.functor (fun t => Functor.congr_obj P.2.property t)
      (grothendieckPrecomp K W.val) c' (d ≫ e) :=
    evalTotalPred_of_evalGrothPred G P.1 P.2.val.functor
      (fun t => Functor.congr_obj P.2.property t) (grothendieckPrecomp K W.val) c' (d ≫ e) h3
  rw [evalId_eq_evalTotalPred G c' (d ≫ e)]
  exact h4


end Stack

end HodgeAtoms

end
