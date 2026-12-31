module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

/-!
# The first Chern class of a complex line bundle with coefficients in `ℤ`

Tau Ceti's `TauCeti.lineFirstChernClass` takes values in singular cohomology with `ULift ℤ`
coefficients, and takes the real structure of the bundle as an argument. This file reads that class
in singular cohomology with `ℤ` coefficients, on the real structure restricted from the complex
one.
-/

public section

noncomputable section

open Bundle

namespace HodgeAtoms

/-- The first Chern class `TauCeti.lineFirstChernClass` of a complex line bundle, on the real
structure restricted from the complex one, carried to singular cohomology with `ℤ` coefficients
by `HodgeAtoms.singularCohomologyULiftEquiv`. -/
@[blueprint "integral_line_first_chern_class"]
def integralLineFirstChernClass
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (hRank : Module.finrank ℂ F = 1) :
    (TopCat.of T).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 :=
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI (t : T) : Module ℝ (E t) := Module.restrictScalars ℝ ℂ (E t)
  letI : IsScalarTower ℝ ℂ F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI (t : T) : IsScalarTower ℝ ℂ (E t) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
  singularCohomologyULiftEquiv ℤ (TopCat.of T) 2 (TauCeti.lineFirstChernClass F E hRank)

end HodgeAtoms
