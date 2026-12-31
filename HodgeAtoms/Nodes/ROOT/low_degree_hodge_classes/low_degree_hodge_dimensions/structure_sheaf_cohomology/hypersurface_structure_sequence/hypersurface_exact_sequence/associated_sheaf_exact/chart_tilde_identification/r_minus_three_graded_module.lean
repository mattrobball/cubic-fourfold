module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Graded.Shift

@[expose] public section

namespace HodgeAtoms

noncomputable section

/-- The total-degree grading of the six-variable complex polynomial ring, regraded by -3.
The ambient module is the polynomial ring itself, and the degree-n piece is its homogeneous
piece of degree n - 3, with the zero submodule in negative degrees. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module"]
def rMinusThreeGradedModule : ℤ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
  TauCeti.Graded.shift
    (fun d : ℤ =>
      if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d.toNat else ⊥)
    (-3)

end

end HodgeAtoms
