module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring

public section
open CategoryTheory
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms

/-- The chart Laurent monomial is the polynomial map applied to the corresponding Laurent power. -/
theorem chartLaurT_eq (k : ℤ) :
    chartLaurT k = chartLaur.presentation.polynomialMap (LaurentPolynomial.T k) := by
  unfold chartLaurT chartLaurPolynomialMap
  rfl

/-- The chart algebra equivalence acts by the transport in the completion package. -/
theorem chartAlgEquiv_apply
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ} (tgt : ConeBulkCompletionData R S GS M degM wt d)
    (x : ↥tgt.algebra) :
    chartAlgEquiv tgt x = (tgt.algebra_eq ▸ x : degreewiseBulkCoordinateCompletion tgt.quotData) := by
  have transport (A B : AlgCat R) (h : A = B) (y : A) :
      (eqToIso h).toAlgEquiv y = (h ▸ y : B) := by
    subst B
    rfl
  exact transport _ _ tgt.algebra_eq x

end HodgeAtoms
