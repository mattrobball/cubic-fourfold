module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.chartW
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.chartW

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TensorProduct
open scoped TensorProduct

namespace HodgeAtoms

/-- Unfolding equation for `chartParamInclLeft`: it is the inclusion of the first tensor factor. -/
@[blueprint "HodgeAtoms.chartParamInclLeft_eq_includeLeftRingHom"]
theorem chartParamInclLeft_eq_includeLeftRingHom (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    chartParamInclLeft a b s t =
      (Algebra.TensorProduct.includeLeftRingHom :
        pairChartRing a b s t →+* chartParamRing a b s t) := by
  rfl

/-- Unfolding equation for `chartParamInclRight`: it is the inclusion of the second tensor factor. -/
@[blueprint "HodgeAtoms.chartParamInclRight_eq_includeRight"]
theorem chartParamInclRight_eq_includeRight (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    chartParamInclRight a b s t =
      (Algebra.TensorProduct.includeRight :
        paramRing a b →ₐ[ℂ] chartParamRing a b s t).toRingHom := by
  rfl

end HodgeAtoms
