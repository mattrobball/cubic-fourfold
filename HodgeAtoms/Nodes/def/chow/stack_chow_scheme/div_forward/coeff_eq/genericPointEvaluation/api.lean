module
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
import all HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
/-- Evaluation of `genericPointEvaluation` at a rational function as global sections. -/
theorem genericPointEvaluation_apply {X : StackInGroupoids.{u}}
    (ξ : StackPoints X) (W : Scheme.{u}) [IsIntegral W]
    (p : StackInGroupoids.Hom (schemeStack W) X)
    (hξ : ∀ t : Spec W.functionField,
      StackPoints.ofObj
        ((p.app (.mk (op (Spec W.functionField)))).toFunctor.obj
          (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
            ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)) t = ξ)
    (s : functionField X ξ) :
    genericPointEvaluation X ξ W p hξ s
      = (Scheme.ΓSpecIso W.functionField).hom.hom
          (s.1 ⟨⟨Spec W.functionField,
              (p.app (.mk (op (Spec W.functionField)))).toFunctor.obj
                (show (schemeStack W).toSchPseudofunctor.obj (.mk (op (Spec W.functionField))) from
                  ⟨⟨W.fromSpecStalk (genericPoint W)⟩⟩)⟩, inferInstance, hξ⟩) := by
  rfl
end HodgeAtoms.Stack
