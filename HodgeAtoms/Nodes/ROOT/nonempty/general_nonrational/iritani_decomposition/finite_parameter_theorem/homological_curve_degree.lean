module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Evaluate the integral first Chern class of an algebraic line bundle on
effective integral curve classes. -/
@[blueprint "homological_curve_degree"]
noncomputable def homologicalCurveDegree
    (Y : SmoothProjectiveComplexVariety)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) :
    ↥(projectiveEffectiveCurveHomology Y.over) →+ ℤ :=
  (NumericalDivisorClass.complexHomologyPairing Y (Quotient.mk _ L)).comp
    (projectiveEffectiveCurveHomology Y.over).subtype

end HodgeAtoms
