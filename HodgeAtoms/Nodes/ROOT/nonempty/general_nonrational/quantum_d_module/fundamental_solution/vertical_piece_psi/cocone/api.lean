module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unit.helpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unit.lift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdTotalMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcompGeneric
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.eval_mark.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u


attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

/-- The abstract descent comparison commutes with arbitrary changes of a labelled point
whose transition arrow satisfies the evaluation square. -/
theorem verticalEvaluationSquare {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (F : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck) :
    let P := stackActionQuotientSlicePresentation G X A
    let V := P.2.val.functor
    let post := V ⋙ stackActionQuotientTotalMap G c
    let image := Pseudofunctor.CoGrothendieck.map d
    let z (t : P.1.CoGrothendieck) : Z.val.Grothendieck :=
      ⟨op (image.obj t).base, (image.obj t).fiber⟩
    let points (t : P.1.CoGrothendieck) :=
      SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
    (∃ χ : ∀ (t : P.1.CoGrothendieck) (l : points t), z t ⟶ F.obj ((post.obj t).fiber.val.obj l),
      (∀ t (l : points t), let y := post.obj t
        let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
        HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (Functor.congr_obj P.2.property t)).op) ∧
      (∀ t {l l' : points t} (a : l ⟶ l'),
        χ t l ≫ F.map ((post.obj t).fiber.val.map a) = χ t l') ∧
      (∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t') (l : points t),
        let f := (post.map m).base
        let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
        let v := (Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l
        coGrothRevHom Z.property.1 (image.map m) ≫ χ t l ≫ F.map v = χ t' l')) →
    let L := Pseudofunctor.Grothendieck.map c ⋙ F
    let J := Pseudofunctor.CoGrothendieck.map d
    let pts := fun t => SchemeActionLabels G ((torsorTotalSpace G).obj (V.obj t).base)
    ∃ χ : ∀ (t : P.1.CoGrothendieck) (l : pts t),
        (⟨op t.base, (J.obj t).fiber⟩ : Z.val.Grothendieck) ⟶ L.obj ((V.obj t).fiber.val.obj l),
      (∀ t (l : pts t), let y := V.obj t
        let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
        HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (Functor.congr_obj P.2.property t)).op) ∧
      ∀ {t t'} (m : t ⟶ t') (l : pts t) (r : pts t')
        (w : (V.obj t').fiber.val.obj r ⟶ (V.obj t).fiber.val.obj l)
        (δ : r ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (V.map m).base)).obj l),
        w ≫ (Functor.Fiber.fiberInclusion.map (V.map m).fiber).app l = (V.obj t').fiber.val.map δ →
        coGrothRevHom Z.property.1 (J.map m) ≫ χ t l = χ t' r ≫ L.map w := by
  intro P V post image z points hd L J pts
  obtain ⟨χ, hb, ha, hm⟩ := hd
  let hobj (t : P.1.CoGrothendieck) (l : pts t) :=
    congrArg F.obj (totalMap_obj_fiber_obj G c (V.obj t) l)
  refine ⟨fun t l => χ t l ≫ eqToHom (hobj t l), ?_, ?_⟩
  · intro t l
    exact (groth_comp_eqToHom_base_heq (χ t l) (hobj t l)).trans (hb t l)
  intro t t' m l r w δ hw
  let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (V.map m).base)).obj l
  have hmap := map_eqToHom_conj_of_heq F
    (totalMap_obj_fiber_obj G c (V.obj t') r)
    (totalMap_obj_fiber_obj G c (V.obj t') l')
    (totalMap_obj_fiber_map_heq G c (V.obj t') δ)
  have ha' := comp_conj_eqToHom_fwd (χ t' r) (χ t' l')
    (F.map (((stackActionQuotientTotalMap G c).obj (V.obj t')).fiber.val.map δ))
    (L.map ((V.obj t').fiber.val.map δ)) (hobj t' r) (hobj t' l') hmap (ha t' δ)
  have hm_map := map_eqToHom_conj_of_heq F
    (totalMap_obj_fiber_obj G c (V.obj t) l)
    (totalMap_obj_fiber_obj G c (V.obj t') l')
    (totalMap_map_fiber_app_heq G c (V.map m) l)
  have hm' := morph_conj_eqToHom_fwd (coGrothRevHom Z.property.1 (J.map m)) (χ t l) (χ t' l')
    (F.map ((Functor.Fiber.fiberInclusion.map
      ((stackActionQuotientTotalMap G c).map (V.map m)).fiber).app l))
    (L.map ((Functor.Fiber.fiberInclusion.map (V.map m).fiber).app l))
    (hobj t l) (hobj t' l') hm_map (hm m l)
  have hv := totalFiberApp_isIso_of_groupoid G A X.property.1 (V.map m) l
  rw [totalFiberApp_def] at hv
  let v := (Functor.Fiber.fiberInclusion.map (V.map m).fiber).app l
  apply (cancel_mono (L.map v)).mp
  exact (Category.assoc _ _ _).trans (hm'.trans (ha'.symm.trans
    ((congrArg (fun k => (χ t' r ≫ eqToHom (hobj t' r)) ≫ k)
      ((congrArg L.map hw.symm).trans (L.map_comp w v))).trans
        (Category.assoc _ _ _).symm)))

/-- The descent comparison commutes with arbitrary changes of a labelled point
whose transition arrow satisfies the evaluation square. -/
theorem verticalEvaluationNaturality {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d) :
    let P := stackActionQuotientSlicePresentation G X A
    let V := P.2.val.functor
    let F := grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))) Z.val
    let L := Pseudofunctor.Grothendieck.map c ⋙ F
    let J := Pseudofunctor.CoGrothendieck.map d
    let pts := fun t => SchemeActionLabels G ((torsorTotalSpace G).obj (V.obj t).base)
    ∃ χ : ∀ (t : P.1.CoGrothendieck) (l : pts t),
        (⟨op t.base, (J.obj t).fiber⟩ : Z.val.Grothendieck) ⟶ L.obj ((V.obj t).fiber.val.obj l),
      (∀ t (l : pts t), let y := V.obj t
        let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
        HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (Functor.congr_obj P.2.property t)).op) ∧
      ∀ {t t'} (m : t ⟶ t') (l : pts t) (r : pts t')
        (w : (V.obj t').fiber.val.obj r ⟶ (V.obj t).fiber.val.obj l)
        (δ : r ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (V.map m).base)).obj l),
        w ≫ (Functor.Fiber.fiberInclusion.map (V.map m).fiber).app l = (V.obj t').fiber.val.map δ →
        coGrothRevHom Z.property.1 (J.map m) ≫ χ t l = χ t' r ≫ L.map w := by
  intro P V F L J pts
  refine verticalEvaluationSquare G c d F ?_
  obtain ⟨χ, hb, ha, hm⟩ := hd
  refine ⟨χ, hb, ha, ?_⟩
  intro t t' m l
  rw [coGrothRevHom_eq_mk]
  exact hm m l

end HodgeAtoms.Stack
