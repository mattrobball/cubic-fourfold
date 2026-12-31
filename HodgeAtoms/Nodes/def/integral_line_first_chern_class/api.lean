module

public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
import all HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv

public section

open Bundle

namespace HodgeAtoms

/-- On any real structure compatible with the complex one, the integral first Chern class is
`TauCeti.lineFirstChernClass` carried to `ℤ` coefficients. -/
theorem integralLineFirstChernClass_eq
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [instR : NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [instM : ∀ t, Module ℝ (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, IsScalarTower ℝ ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (hRank : Module.finrank ℂ F = 1) :
    integralLineFirstChernClass T F E hRank =
      singularCohomologyULiftEquiv ℤ (TopCat.of T) 2 (TauCeti.lineFirstChernClass F E hRank) := by
  obtain rfl : instR = NormedSpace.restrictScalars ℝ ℂ F := by
    ext r x
    exact (algebraMap_smul ℂ r x).symm
  obtain rfl : instM = fun t => Module.restrictScalars ℝ ℂ (E t) := by
    funext t
    ext r x
    exact (algebraMap_smul ℂ r x).symm
  rfl

end HodgeAtoms
