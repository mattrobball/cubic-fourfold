module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_torsor
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_group
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_restrict
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_values
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false


attribute [local irreducible] stackActionQuotientSlicePresentation

/-- A comparison of two families of torsors, natural over their tests,
equivariant for the given group map, and preserving the value of the marked map. -/
structure HasTorsorComparison {S : Scheme.{u}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) {X : FppfSliceStack S}
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {E : Type*} [Category E] (F : E ⥤ StackActionQuotientTotal H R)
    (W : E ⥤ StackActionQuotientTotal G A) : Prop where
  maps :
    ∃ φ : ∀ t, ((torsorTotalSpace H).obj (F.obj t).base).X ⟶ ((torsorTotalSpace G).obj (W.obj t).base).X,
      (∀ t, ∃ h : (F.obj t).base.base = (W.obj t).base.base,
        φ t ≫ (W.obj t).base.fiber.π = (F.obj t).base.fiber.π ≫ eqToHom h) ∧
      (∀ t {V : Over S} (g : V ⟶ H.X) (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        (g • p) ≫ φ t = (g ≫ ρ.hom.hom) • (p ≫ φ t)) ∧
      (∀ {t t' : E} (m : t ⟶ t'),
        ((torsorTotalSpace H).map (F.map m).base).hom ≫ φ t' =
          φ t ≫ ((torsorTotalSpace G).map (W.map m).base).hom) ∧
      ∀ t (V : Over S) (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        Nonempty (coherentEquivariantMap_at H R ((torsorTotalSpace H).obj (F.obj t).base) V p (F.obj t).fiber ≅
          coherentEquivariantMap_at G A ((torsorTotalSpace G).obj (W.obj t).base) V (p ≫ φ t) (W.obj t).fiber)

/-- The original and changed quotient presentations have a natural equivariant
map between their torsors, over the test scheme. -/
theorem changeGroupMap_slice {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _)) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let P := stackActionQuotientSlicePresentation H X R
    let F := P.2.val.functor
    let d := torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack G X A) A c
    let W := Pseudofunctor.CoGrothendieck.map d ⋙ (stackActionQuotientSlicePresentation G X A).2.val.functor
    HasTorsorComparison ρ (X := X) R A F W := by
  intro R P F d W
  have hw (t : P.1.CoGrothendieck) : (F.obj t).base.base = (W.obj t).base.base := by
    have e : (F.obj t).base.base = t.base := Functor.congr_obj P.2.property t
    have e' : (W.obj t).base.base = t.base :=
      Functor.congr_obj (stackActionQuotientSlicePresentation G X A).2.property
        ((Pseudofunctor.CoGrothendieck.map d).obj t)
    exact e.trans e'.symm
  exact ⟨markedChart_torsor_evaluation ρ X A P.1 F W hw (markedChart_change_arrows ρ X A c hc)⟩

end HodgeAtoms.Stack
