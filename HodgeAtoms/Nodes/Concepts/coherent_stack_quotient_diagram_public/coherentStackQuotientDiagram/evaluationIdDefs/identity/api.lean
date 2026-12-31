module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEvalHelpers

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Label-dropping functor out of the Grothendieck category of the trivial action, written
directly on components so it matches `IsTorsorQuotientCoconeEvaluationId` syntactically. -/
noncomputable abbrev idForgetLabels {S : Scheme.{u}} (G : Grp (Over S))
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

/-- Abstract evaluation predicate over an arbitrary presentation stack and total-category functor
into the trivial-action quotient total category. -/
def evalIdPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S)
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (post : Pstack.CoGrothendieck ⥤
      StackActionQuotientTotal G (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val))
    (hP : ∀ t, (post.obj t).base.base = t.base)
    (d : Pstack ⟶ Z.val) : Prop :=
  let F := idForgetLabels G Z
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : Pstack.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : Pstack.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  ∃ χ : ∀ (t : Pstack.CoGrothendieck) (l : points t),
      z t ⟶ F.obj ((post.obj t).fiber.val.obj l),
    (∀ (t : Pstack.CoGrothendieck) (l : points t),
      let y := post.obj t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
    (∀ (t : Pstack.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ F.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    (∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      reverse m ≫ χ t l ≫ F.map (totalFiberApp G (post.map m) l) = χ t' l')

/-- `IsTorsorQuotientCoconeEvaluationId` equals `evalIdPred` on the quotient slice presentation. -/
theorem evalId_eq_evalIdPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) :
    IsTorsorQuotientCoconeEvaluationId G X Z A c d =
      evalIdPred G Z
        (stackActionQuotientSlicePresentation G X A).1
        ((stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
          stackActionQuotientTotalMap G c)
        (fun t => CategoryTheory.Functor.congr_obj
          (stackActionQuotientSlicePresentation G X A).2.property t)
        d := by
  unfold IsTorsorQuotientCoconeEvaluationId evalIdPred totalFiberApp
  dsimp only
  rfl

/-- Abstract evaluation-arrow witness proposition for an arbitrary stack `P` and presentation
functor `Pfun` into `StackActionQuotientTotal G A`, using `grothMapForgetObj` and
`grothMapForget` to shield `Pseudofunctor.comp` from kernel unfolding. -/
def IdentityEvaluationArrData {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (Pfun : P.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hproj : Pfun ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget P)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action) : Prop :=
  let pF := Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))
  ∃ arr : ∀ (t : P.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
      (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck) ⟶
      grothMapForgetObj pF A.action P c ((Pfun.obj t).fiber.val.obj l),
    (∀ t l, HEq (arr t l).base
      (l.fiber.down.as ≫ (Pfun.obj t).base.fiber.π ≫
        eqToHom (Functor.congr_obj hproj t)).op) ∧
    (∀ t {l l'} (a : l ⟶ l'),
      arr t l ≫ grothMapForget pF A.action P c ((Pfun.obj t).fiber.val.map a) = arr t l') ∧
    (∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l),
      let fm := Pfun.map m
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map fm.base)).obj l
      ({ base := ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).base.op,
         fiber := @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).fiber
           ((hP (op t.base)).all_isIso _) } :
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').fiber⟩ : P.Grothendieck) ⟶
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck)) ≫
        arr t l ≫ grothMapForget pF A.action P c (totalFiberApp G fm l) = arr t' l')

/-- Constructor lemma for `IdentityEvaluationArrData` so callers need not unfold it. -/
theorem IdentityEvaluationArrData.intro {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (Pfun : P.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hproj : Pfun ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget P)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action)
    (arr : ∀ (t : P.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
      (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck) ⟶
      grothMapForgetObj (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
        A.action P c ((Pfun.obj t).fiber.val.obj l))
    (h_base : ∀ t l, HEq (arr t l).base
      (l.fiber.down.as ≫ (Pfun.obj t).base.fiber.π ≫
        eqToHom (Functor.congr_obj hproj t)).op)
    (h_label : ∀ t {l l'} (a : l ⟶ l'),
      arr t l ≫ grothMapForget (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
        A.action P c ((Pfun.obj t).fiber.val.map a) = arr t l')
    (h_morph : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l),
      let fm := Pfun.map m
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map fm.base)).obj l
      ({ base := ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).base.op,
         fiber := @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).fiber
           ((hP (op t.base)).all_isIso _) } :
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').fiber⟩ : P.Grothendieck) ⟶
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck)) ≫
        arr t l ≫ grothMapForget (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
          A.action P c (totalFiberApp G fm l) = arr t' l') :
    IdentityEvaluationArrData G A P hP Pfun hproj c :=
  ⟨arr, h_base, h_label, h_morph⟩

/-- Build `evalIdPred` for the identity morphism from `IdentityEvaluationArrData` over an
arbitrary stack `Z` and presentation functor `Pfun`. -/
theorem evalIdPred_of_arrData {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Z : FppfSliceStack S)
    (Pfun : Z.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hproj : Pfun ⋙ stackActionQuotientProjection G A = Pseudofunctor.CoGrothendieck.forget Z.val)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (h : IdentityEvaluationArrData G A Z.val Z.property.1 Pfun hproj c) :
    evalIdPred G Z Z.val (Pfun ⋙ stackActionQuotientTotalMap G c)
      (fun t => Functor.congr_obj hproj t) (𝟙 Z.val) := by
  rcases h with ⟨arr, h_base, h_label, h_morph⟩
  have hstrip : ∀ {a b d : Z.val.Grothendieck} (f : a ⟶ b) (e : b = d),
      HEq (f ≫ eqToHom e).base f.base := by
    rintro a b _ f rfl
    rw [eqToHom_refl, Category.comp_id]
  refine ⟨fun t l => arr t l ≫ eqToHom (evalTarget_eq G A Z.val c (Pfun.obj t) l),
    ?_, ?_, ?_⟩
  · intro t l
    exact (hstrip (arr t l) _).trans (h_base t l)
  · intro t l l' a
    exact evalLabelLaw_free G A Z.val c (Pfun.obj t) a (arr t l) (arr t l') (h_label t a)
  · intro t t' m l
    let r : (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).obj t').base,
        ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).obj t').fiber⟩ : Z.val.Grothendieck) ⟶
      (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).obj t).fiber⟩ : Z.val.Grothendieck) :=
      ⟨((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).map m).base.op,
       @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).map m).fiber
         ((Z.property.1 (op t.base)).all_isIso _)⟩
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
    exact evalMorphLaw_free G A Z.val c r (Pfun.map m) l (arr t l) (arr t' l') (h_morph m l)

/-- Produce an `IsTorsorQuotientCoconeEvaluationId` witness for the identity morphism on the
quotient slice presentation from `IdentityEvaluationArrData`. -/
theorem isTorsorQuotientCoconeEvaluationId_of_arrData {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G)
      (stackActionQuotientSlicePresentation G X A).1).action)
    (h : IdentityEvaluationArrData G A
      (stackActionQuotientSlicePresentation G X A).1
      (stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property).1
      (stackActionQuotientSlicePresentation G X A).2.val.functor
      (stackActionQuotientSlicePresentation G X A).2.property c) :
    IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A c (𝟙 _) := by
  exact Eq.mp
    (evalId_eq_evalIdPred G (X := X)
      (Z := ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩)
      c (𝟙 _)).symm
    (evalIdPred_of_arrData G A
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      (stackActionQuotientSlicePresentation G X A).2.val.functor
      (stackActionQuotientSlicePresentation G X A).2.property c h)

end HodgeAtoms.Stack
