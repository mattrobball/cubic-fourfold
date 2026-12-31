module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Alternating.Basic
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Topology.Algebra.Module.FiniteDimension

public noncomputable section

namespace HodgeAtoms

universe u

/-- The degree-`a + b` eigenspace of the complex structure `v ↦ i • v` in algebraic alternating
maps, transported from continuous alternating maps for the real module topology on `W`. -/
@[blueprint "complex_type_eigenspace"]
def complexTypeEigenspace (W : Type u) [AddCommGroup W] [Module ℂ W] (a b : ℕ) :
    Submodule ℂ (W [⋀^Fin (a + b)]→ₗ[ℝ] ℂ) :=
  letI : TopologicalSpace W := moduleTopology ℝ W
  letI : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℝ W
  let Jc : W →L[ℝ] W :=
    ⟨(LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ,
      IsModuleTopology.continuous_of_linearMap _⟩
  (Module.End.eigenspace (Jc.alternatingDerivation (ι := Fin (a + b)) (F := ℂ))
    (((a : ℂ) - b) * Complex.I)).map ContinuousAlternatingMap.toAlternatingMapLinear

end HodgeAtoms
