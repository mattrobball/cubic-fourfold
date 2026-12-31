module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_line.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api

import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_natural
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_restrict
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option cleanup.letToHave false
attribute [local irreducible] stackActionQuotientSlicePresentation

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "P(" X "," A ")" => stackActionQuotientSlicePresentation T X A
set_option quotPrecheck false in
local notation "U(" X "," A ")" => stackActionQuotientSliceStack T X A

/-- For change of a rank one torus acting on a slice stack, there is an identity evaluation cocone for which the original torsor of each restricted quotient object maps naturally and equivariantly over its base to the torsor of the changed object. -/
theorem bigJFixed_character_torsor (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    ∃ (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action),
    IsTorsorQuotientCoconeEvaluationId T X U(X,A) A c (𝟙 _) ∧
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let d := torsorQuotientCoconeDescentMap ρ X U(X,A) A c
    let F := P(X,R).2.val.functor
    let H := Pseudofunctor.CoGrothendieck.map d ⋙ P(X,A).2.val.functor
    ∃ φ : ∀ t : P(X,R).1.CoGrothendieck,
        ((torsorTotalSpace T).obj (F.obj t).base).X ⟶ ((torsorTotalSpace T).obj (H.obj t).base).X,
      (∀ t, ∃ h : (F.obj t).base.base = (H.obj t).base.base,
        φ t ≫ (H.obj t).base.fiber.π = (F.obj t).base.fiber.π ≫ eqToHom h) ∧
      (∀ t {V : Over S} (g : V ⟶ (T).X) (s : V ⟶ ((torsorTotalSpace T).obj (F.obj t).base).X),
        (g • s) ≫ φ t = (g ≫ ρ.hom.hom) • (s ≫ φ t)) ∧
      ∀ {t t' : P(X,R).1.CoGrothendieck} (m : t ⟶ t'),
        ((torsorTotalSpace T).map (F.map m).base).hom ≫ φ t' =
          φ t ≫ ((torsorTotalSpace T).map (H.map m).base).hom := by
  refine (exists_identityEvaluationCocone_concrete T X A).elim fun c hc => ⟨c, hc, ?_⟩
  intro R d F W
  have hw (t : P(X,R).1.CoGrothendieck) : (F.obj t).base.base = (W.obj t).base.base := by
    have e : (F.obj t).base.base = t.base := Functor.congr_obj P(X,R).2.property t
    have e' : (W.obj t).base.base = t.base :=
      Functor.congr_obj P(X,A).2.property ((Pseudofunctor.CoGrothendieck.map d).obj t)
    exact e.trans e'.symm
  exact markedChart_torsor_natural ρ X A P(X,R).1 F W hw
    (markedChart_change_arrows ρ X A c hc)

end HodgeAtoms
