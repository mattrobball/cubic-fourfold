module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdReverse
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcompGeneric
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.grothendieck_iso

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u

/-- Reformulation of the identity-action evaluation predicate using `Pseudofunctor.Grothendieck.map`
and `grothendieckPrecomp` directly over an abstract presentation functor. -/
def evalPostPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : Pstack ⟶ Z.val) : Prop :=
  let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
  let z (t : Pstack.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
      ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩
  let points (t : Pstack.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)
  ∃ χ : ∀ (t : Pstack.CoGrothendieck) (l : points t),
      z t ⟶ (grothendieckPrecomp K Z.val).obj
        ((Pseudofunctor.Grothendieck.map c).obj ((Pfun.obj t).fiber.val.obj l)),
    (∀ (t : Pstack.CoGrothendieck) (l : points t),
      let y := Pfun.obj t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
    (∀ (t : Pstack.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ (grothendieckPrecomp K Z.val).map
        ((Pseudofunctor.Grothendieck.map c).map ((Pfun.obj t).fiber.val.map a)) = χ t l') ∧
    (∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
      let g := (Functor.Fiber.fiberInclusion.map (Pfun.map m).fiber).app l
      ({ base := ((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
         fiber := groupoidInv (Z.property.1 _) ((Pseudofunctor.CoGrothendieck.map d).map m).fiber } :
        z t' ⟶ z t) ≫
        χ t l ≫ (grothendieckPrecomp K Z.val).map ((Pseudofunctor.Grothendieck.map c).map g) =
        χ t' l')

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition preserves `evalPostPred` for any abstract presentation functor. -/
theorem evalPostPred_postcomp {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z W : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    {c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {c' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) W.val).action}
    {d : Pstack ⟶ Z.val} (e : Z.val ⟶ W.val)
    (hη : c ≫ (CategoryTheory.Grothendieck.forget
      (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft e ≅ c')
    (hd : evalPostPred G Pstack Pfun hP c d) :
    evalPostPred G Pstack Pfun hP c' (d ≫ e) := by
  let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
  obtain ⟨χ, hb, ha, hm⟩ := hd
  obtain ⟨ρ, hρ⟩ := grothendieck_map_iso hη
  refine ⟨fun t l => (Pseudofunctor.Grothendieck.map e).map (χ t l) ≫
    (grothendieckPrecomp K W.val).map (ρ.hom.app ((Pfun.obj t).fiber.val.obj l)),
    ?_, ?_, ?_⟩
  · intro t l
    rw [postcomp_base K e ρ hρ (χ t l)]
    exact hb t l
  · intro t l l' a
    exact postcomp_fiber K e ρ ((Pfun.obj t).fiber.val.map a) (ha t a)
  · intro t t' m l
    exact postcomp_morph K e ρ
      (coGrothendieck_reverse_eq (fun V => Z.property.1 V.as) (fun V => W.property.1 V.as) d e m)
      ((Functor.Fiber.fiberInclusion.map (Pfun.map m).fiber).app l)
      (hm m l)

end Stack

end HodgeAtoms

end
