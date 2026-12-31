module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.integral_tests

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack _root_.AlgebraicGeometry
namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- The stage value of a mixed cycle is determined by ordinary pairings after
multiplying the cycle by a positive cover degree. -/
theorem bigJFixed_mixed_tests {R : Type} [Semiring R] (P : Polynomial R)
    (f : R → ℂ) (hf : f 0 = 0) (s : ℕ)
    {n : ℕ} {Y : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s) Y (borelApproximation PUnit.{1} s))
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (t : ℕ)
    (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ))
    (d : ℕ) (hd : 0 < d) :
    letI := D.hausdorff
    letI := D.charts
    letI := D.compact
    letI := D.integral
    letI := D.noetherian
    letI := D.projective
    letI := D.finiteType
    let cl : rationalChowGroup (D.M PUnit.unit).X (t : ℤ) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) :=
      (show _ →ₗ[ℚ] Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) from
        projectiveCycleClass D.P (t : ℤ)).comp
          (((exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ).comp
            (chowProperPushforward ℂ (t : ℤ) (D.hM PUnit.unit) D.hP
              (D.ev PUnit.unit) (D.proper PUnit.unit)))
    let B := borelApproximation PUnit.{1} s
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    ∀ (γ : Homology ℚ B (2*s)),
      qToCHomology B (2*s) γ = coefficientFundamentalClass ℂ (2*s) B D.orientation →
      (∀ i ≤ s, mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint D.P)) (2*t)
        (((ordinaryCohomologyPullback ℂ D.p.hom l) ^ i *
          externalCupProduct ℂ n D.pr x) (2*t)) (cl ((d : ℚ) • z)) =
        (d : ℂ) * (f (P.coeff (s-i)) * mixedKroneckerPairing ℂ B (2*s) ((l ^ s) (2*s)) γ)) →
    ∀ m : ℕ, bigJFixed_shifted_test s m
      (∑ i ∈ P.support, LaurentPolynomial.T (i : ℤ) *
        algebraMap ℂ (LaurentPolynomial ℂ) (f (P.coeff i))) (bigJFixed_mixed_integral D x t z) := by
  intro cl B l γ hγ h
  let := D.hausdorff
  let := D.charts
  let := D.compact
  rw [bigJFixed_mixed_integral_apply]
  refine bigJFixed_integral_tests P f hf s D.orientation γ hγ (TopCat.of (ComplexPoint D.P))
    D.p (2*t) (cl z) (externalCupProduct ℂ n D.pr x) ?_
  intro i hi
  have ht := h i hi
  rw [map_smul, map_smul, Rat.smul_def, Rat.cast_natCast] at ht
  exact mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne') ht

end HodgeAtoms
