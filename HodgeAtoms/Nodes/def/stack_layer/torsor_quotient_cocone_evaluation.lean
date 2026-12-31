module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A single identification on the universal torsor, compatible both with every
labelled arrow and with every arrow of torsors with equivariant maps. -/
@[blueprint "torsor_quotient_cocone_evaluation"]
def IsTorsorQuotientCoconeEvaluation {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val) : Prop := by
  let labels := yonedaGrp.map ρ
  let trivial := trivialCoherentAction (yonedaGrp.obj G) Z.val
  let B := trivial.restrictGroup labels
  let P := stackActionQuotientSlicePresentation H X (A.restrictGroup labels)
  let post := P.2.val.functor ⋙ stackActionQuotientTotalMap H
    (CoherentGroupPresheafAction.restrictGroupHom labels (A := A) (A' := trivial) c)
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : P.1.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let forgetLabels (x : B.action.Grothendieck) : Z.val.Grothendieck :=
    ⟨x.base.base, x.fiber⟩
  let forgetArrow {x y : B.action.Grothendieck} (f : x ⟶ y) :
      forgetLabels x ⟶ forgetLabels y := ⟨f.base.base, f.fiber⟩
  let points (t : P.1.CoGrothendieck) :=
    SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)
  let eval (t : P.1.CoGrothendieck) (l : points t) :=
    forgetLabels ((post.obj t).fiber.val.obj l)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : P.1.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  exact ∃ χ : ∀ (t : P.1.CoGrothendieck) (l : points t), z t ⟶ eval t l,
    (∀ (t : P.1.CoGrothendieck) (l : points t), let y := post.obj t
      let b : y.base.base = t.base := CategoryTheory.Functor.congr_obj P.2.property t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op) ∧
    (∀ t {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ forgetArrow ((post.obj t).fiber.val.map a) = χ t l') ∧
    ∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap H ((torsorTotalSpace H).map f)).obj l
      let v := ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l)
      reverse m ≫ χ t l ≫ forgetArrow v = χ t' l'


end HodgeAtoms.Stack
