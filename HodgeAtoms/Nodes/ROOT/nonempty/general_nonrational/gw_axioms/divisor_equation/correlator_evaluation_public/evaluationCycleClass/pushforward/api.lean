module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology.Singular

namespace HodgeAtoms.Stack

/-- The evaluation cycle of a Chow class of the stack of stable maps is the cycle class of its pushforward
along the product evaluation map. -/
theorem evaluationCycleClass_eq_pushforward (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (d : ℕ)
    (a : rationalChowGroup (stableMapDMRealization Y n β).X (d : ℤ))
    [AlgebraicGeometry.IsIntegral (schemePower Y.over n).left]
    [IsLocallyNoetherian (schemePower Y.over n).left] [IsProjective (schemePower Y.over n).hom]
    [LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (CommRingCat.of ℂ))]
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (stableMapDMRealization Y n β) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (stableMapDMRealization Y n β)) :
    let P : StackOver (Spec (CommRingCat.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩
    ∀ (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (hp : IsProperMorphismDMStacks hM hP (evaluationProductMorphism Y n β)),
      evaluationCycleClass Y n β d a =
        projectiveCycleClass (schemePower Y.over n) (d : ℤ)
          (LinearMap.lTensor ℚ
            (chowGroupSchemeStackHom ℂ (schemePower Y.over n).left (d : ℤ)).toIntLinearMap
            (chowProperPushforward ℂ (d : ℤ) hM hP (evaluationProductMorphism Y n β) hp a)) := by
  intro P hP hp
  rfl

end HodgeAtoms.Stack
