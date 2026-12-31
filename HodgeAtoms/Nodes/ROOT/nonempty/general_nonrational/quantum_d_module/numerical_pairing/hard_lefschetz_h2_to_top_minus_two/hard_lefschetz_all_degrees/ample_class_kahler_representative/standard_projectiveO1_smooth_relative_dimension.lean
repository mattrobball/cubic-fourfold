module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- The standard projective scheme over `Spec ℂ` is smooth of relative dimension `n`. -/
@[blueprint "standard_projectiveO1_smooth_relative_dimension"]
theorem standardProjectiveO1_smoothOfRelativeDimension (n : ℕ) :
    SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  have h : (standardProjectiveO1 n).1.hom = AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ :=
    Proj.toSpecCoeff_def (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
  exact h ▸ projectiveSpace_toSpec_smoothOfRelativeDimension n ℂ

end HodgeAtoms
