module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree
public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- On an effective integral curve class `β`, `homologicalCurveDegree Y L β` is the ambient
complex homology pairing `⟨[L], β⟩` of the numerical divisor class
`[L] = NumericalDivisorClass.mk Y.structureMap L` (the quotient class of `L` in `N¹(Y)`) with
the underlying integral homology class `β.1`: the integral evaluation descended through
numerical equivalence, so `⟨[L], β⟩ = ⟨c₁(L), β⟩`. No ampleness of `L` is assumed. -/
theorem homologicalCurveDegree_apply
    (Y : SmoothProjectiveComplexVariety)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (β : ↥(projectiveEffectiveCurveHomology Y.over)) :
    homologicalCurveDegree Y L β =
      NumericalDivisorClass.complexHomologyPairing Y
        (NumericalDivisorClass.mk Y.structureMap L) β.1 := by
  rw [NumericalDivisorClass.mk_def]
  rfl

end HodgeAtoms
