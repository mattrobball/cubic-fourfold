module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import Mathlib.Data.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.ample_restriction_positive_euler_degree.torsion_class_not_ample.ample_torsion_quasi_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.ample_restriction_positive_euler_degree.torsion_class_not_ample.curve_not_quasi_affine

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- No torsion line-bundle class is ample on a projective integral curve over ℂ: a positive
power of an ample class would be ample, so the trivial class would be ample, so the curve
would be quasi-affine, so proper would make it finite over ℂ, hence of dimension zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.ample_restriction_positive_euler_degree.torsion_class_not_ample"]
theorem not_isAmple_of_pow_eq_one
    (C : AlgebraicGeometry.Scheme.{0}) [C.Over (AlgebraicGeometry.Spec (.of ℂ))] [C.IsCurveOver ℂ]
    (a : TauCeti.AlgebraicGeometry.LineBundleClass C) (n : ℕ) (hn : 0 < n)
    (h : a.IsAmple) (h1 : a ^ n = 1) : False := by
  exact curve_not_quasi_affine (K := ℂ) C
    (ample_torsion_quasi_affine C a n hn h h1)

end HodgeAtoms
