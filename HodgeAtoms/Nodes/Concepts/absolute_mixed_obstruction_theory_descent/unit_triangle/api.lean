module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
import all HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- The marked quotient unit is represented by a diagram with compatible section labels
whose evaluations recover the action section. -/
theorem unitSection_labelTriangle {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let j := (stackActionQuotient_unit_marked_exists G X A).choose
    let e := actionSectionFunctor A X.property.1
    ∃ (Y : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (_ : Pseudofunctor.CoGrothendieck.map j ⋙ P.2.val.functor ≅ Y)
      (l : ∀ x, SchemeActionLabels G ((torsorTotalSpace G).obj (Y.obj x).base))
      (i : ∀ x, (Y.obj x).fiber.val.obj (l x) ≅ e.obj (op x)),
    (∀ x, IsIso ((l x).fiber.down.as ≫ (Y.obj x).base.fiber.π)) ∧
    (∀ {x y : X.val.CoGrothendieck} (f : x ⟶ y), ∃ m : l y ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map (Y.map f).base)).obj (l x),
      ((i y).hom ≫ e.map f.op ≫ (i x).inv) ≫ totalFiberApp G (Y.map f) (l x) =
        (Y.obj y).fiber.val.map m) := by
  intro P j e
  obtain ⟨N, mk, _, rel, θ, _⟩ := (stackActionQuotient_unit_marked_exists G X A).choose_spec.2
  let s := trivialTorsorPointedFamily G
  refine ⟨N.functor, θ, fun x => unitLabel (s.sec x.base), mk, ?_, ?_⟩
  · intro x
    change IsIso (s.sec x.base ≫ ((trivialTorsorFunctor G).obj x.base).fiber.π)
    rw [s.sec_π]
    infer_instance
  · intro x y f
    let m := (schemeActionSectionRestrictionArrow G
      ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map f.base))
      ((trivialTorsorFunctor G).map f.base).base (s.sec x.base) (s.sec y.base)
      (s.sec_map f.base).symm).val
    refine ⟨m, ?_⟩
    rw [totalFiberApp_def]
    erw [Category.assoc (mk y).hom, Category.assoc (e.map f.op)]
    exact rel f m
end HodgeAtoms.Stack
