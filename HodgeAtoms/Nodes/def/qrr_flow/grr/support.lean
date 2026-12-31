module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.summand.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

/-- A single Bernoulli summand vanishes in inverse degree p once p is below the
monomial support l + j - 1 of its prefactor (and everywhere when the prefactor
is a constant). -/
theorem qrrFlowGRRSupport (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ) (j l : ℕ) (α : W)
    (r p : ℕ) (h : l + j - 1 = 0 ∨ p < l + j - 1) :
    ((qrrFlowGRRSummand F hW V φ deg n d w k o q j l α).coeff r).coeff p = 0 := by
  rw [qrrFlowGRRSummand_eq]
  dsimp only
  rcases h with h | h
  · simp [h, QRR.twistParameter]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun t ht => ?_
    have htp := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
    have hne : l + j - 1 ≠ t.1 := by omega
    simp [Polynomial.coeff_monomial, hne]

end HodgeAtoms

