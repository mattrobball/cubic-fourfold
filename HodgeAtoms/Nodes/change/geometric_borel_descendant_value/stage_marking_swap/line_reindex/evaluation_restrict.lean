module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict_group
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict_whisker

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Evaluating a cocone after restriction of the group along `ρ` is evaluating the restricted cocone. -/
theorem IsTorsorQuotientCoconeEvaluation.iff_restrictGroup {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val) :
    IsTorsorQuotientCoconeEvaluation ρ X Z A c d ↔
      IsTorsorQuotientCoconeEvaluationId H X Z (A.restrictGroup (yonedaGrp.map ρ))
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
            (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c ≫
          eqToHom (congrArg CoherentGroupPresheafAction.action
            (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z.val))) d := by
  exact restrictGroupEvalBody_iff_restrictGroup ρ X Z A c d

/-- An action map that intertwines a cocone with an endomorphism of its target still does so after
restriction of the group along `ρ`. -/
theorem restrictGroupHom_whiskerLeft_iso {S : Scheme.{u}} {G H : Grp (Over S)} (ρ : H ⟶ G)
    {X Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z).action)
    (t : A.action ⟶ A.action) (e : Z ⟶ Z)
    (h : Nonempty (t ≫ c ≅ c ≫ (CategoryTheory.Grothendieck.forget
      (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft e)) :
    let κ := eqToHom (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z))
    Nonempty ((CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
        (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c ≫ κ) ≫
          (CategoryTheory.Grothendieck.forget
            (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor.whiskerLeft e ≅
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := A) t ≫
        CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
          (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c ≫ κ) := by
  exact restrictGroupHom_whiskerLeft_iso_of_nonempty ρ A c t e h

end HodgeAtoms.Stack
