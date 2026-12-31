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

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationRestriction

/-- Restriction of the marked quotient unit at its distinguished sections recovers the
action section on arrows as well as on objects. -/
theorem mixedUnitRestrictions {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let N := (stackActionQuotient_unit_marked_exists G X A).choose_spec.2.choose
    let Y := N.functor
    let T := actionSectionFunctor A X.property.1
    let σ := trivialTorsorPointedFamily G
    ∃ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅ T.obj (op x)),
      (∀ x, ∃ h, (i x).hom.base = eqToHom h) ∧
      (∀ x, (eqToHom (Functor.congr_obj N.functor_forget x).symm).base ≫ s x = σ.sec x.base ≫ ((torsorTotalSpace G).map
        (eqToHom (Functor.congr_obj N.functor_forget x).symm)).hom) ∧
      ∀ {x y : X.val.CoGrothendieck} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace G).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A X.property.1 (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ T.map f.op ≫ (i x).inv := by
  have H := (stackActionQuotient_unit_marked_exists G X A).choose_spec.2.choose_spec
  generalize (stackActionQuotient_unit_marked_exists G X A).choose_spec.2.choose = N at H ⊢
  intro _ Y T σ
  obtain ⟨mk, hvert, rel, _⟩ := H
  refine ⟨fun x => σ.sec x.base, mk, hvert, ?_, ?_⟩
  · intro x
    change 𝟙 _ ≫ σ.sec x.base = _ ≫ ((torsorTotalSpace G).map (𝟙 ((trivialTorsorFunctor G).obj x.base))).hom
    rw [(torsorTotalSpace G).map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  · intro x y f
    have h : (Y.map f).base.base ≫ σ.sec y.base = σ.sec x.base ≫ ((torsorTotalSpace G).map (Y.map f).base).hom :=
      (σ.sec_map f.base).symm
    refine ⟨h, ?_⟩
    symm
    apply (pointedQuotientEvaluationRestriction G A X.property.1 (Y.map f) (Y.map f).base.base
      (σ.sec x.base) (σ.sec y.base) h).property.2.2
    rw [Category.assoc, Category.assoc]
    exact rel f _
end HodgeAtoms.Stack
