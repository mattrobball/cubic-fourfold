module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.integral_line_first_chern_class
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.def.integral_line_first_chern_class.api
import HodgeAtoms.Nodes.def.iritani.complex_integral_lift

public section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- Change the coefficients of a lift of a topological line class, for
any compatible real structures on the bundle and model fibre. -/
theorem topological_line_lift_complex
    (X : Type) [TopologicalSpace X]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (E : X → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℝ (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, IsScalarTower ℝ ℂ (E t)] [∀ t, TopologicalSpace (E t)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    (r : Module.finrank ℂ F = 1) {B : TopCat.{0}} (i : TopCat.of X ⟶ B)
    (h : ∃ c : B.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      TopCat.singularCohomologyMap i 2 c = integralLineFirstChernClass X F E r) :
    ∃ a : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      TopCat.singularCohomologyMap i 2 a =
        singularCohomologyULiftEquiv ℂ (TopCat.of X) 2
          ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of X)).1.2 2
            (TauCeti.lineFirstChernClass F E r)) := by
  obtain ⟨c, hc⟩ := h
  have he : HEq (integralLineFirstChernClass X F E r)
      (singularCohomologyULiftEquiv ℤ (TopCat.of X) 2 (TauCeti.lineFirstChernClass F E r)) :=
    heq_of_eq (integralLineFirstChernClass_eq X F E r)
  exact complex_lift_of_integral_lift i (TauCeti.lineFirstChernClass F E r)
    CategoryTheory.Linear.preadditiveIntLinear c ((heq_of_eq hc).trans he)

end HodgeAtoms
