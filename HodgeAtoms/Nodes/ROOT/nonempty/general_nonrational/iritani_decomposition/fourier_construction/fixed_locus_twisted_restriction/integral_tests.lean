module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shifted_polynomial
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

public section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeAtoms

/-- A rational fundamental cycle on the base normalizes all complementary
power tests. Pairing identities on the source then determine every shifted
value of the virtual pushforward. -/
theorem bigJFixed_integral_tests {R : Type} [Semiring R] (P : Polynomial R)
    (f : R → ℂ) (hf : f 0 = 0) (s : ℕ)
    [T2Space (borelApproximation PUnit.{1} s)] [CompactSpace (borelApproximation PUnit.{1} s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ) (2 * s))
    (γ : Homology ℚ (borelApproximation PUnit.{1} s) (2*s))
    (hγ : qToCHomology _ _ γ = coefficientFundamentalClass ℂ (2*s) _ o)
    (X : TopCat.{0}) (p : X ⟶ borelApproximation PUnit.{1} s)
    (v : ℕ) (z : Homology ℚ X v) (w : OrdinaryCohomologyRing X ℂ) :
    let B := borelApproximation PUnit.{1} s
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    (∀ i ≤ s, mixedKroneckerPairing ℂ X v
      (((ordinaryCohomologyPullback ℂ p.hom l) ^ i * w) v) z =
      f (P.coeff (s-i)) * mixedKroneckerPairing ℂ B (2*s) ((l ^ s) (2*s)) γ) →
    ∀ t : ℕ, bigJFixed_shifted_test s t
      (∑ i ∈ P.support, LaurentPolynomial.T (i : ℤ) *
        algebraMap ℂ (LaurentPolynomial ℂ) (f (P.coeff i)))
      (cohomologyInvTotal (virtualBorelPushforward ℂ (2*s) v o p (qToCHomology X v z) w)) := by
  intro B l h
  obtain ⟨tr, hinj, htr⟩ := bigJFixed_trace_projection s o
  have he := htr B (𝟙 B) (2*s) γ (l ^ s) 0
  rw [pow_zero, one_mul, pow_zero, one_mul] at he
  have ht : (cohomologyInvTotal (virtualBorelPushforward (B := ↥B) ℂ (2*s) (2*s)
      o (𝟙 B) (qToCHomology B (2*s) γ) (l ^ s))) (2*s) = (l ^ s) (2*s) := by
    rw [cohomologyInvTotal_apply]
    apply (tauCap_coefficientFundamentalClass_bijective (K := ℂ) (M := ↥B) (2*s) 0 o).injective
    have htop := virtualBorelPushforward_top_cap (B := ↥B) o (𝟙 B)
      (qToCHomology B (2*s) γ) (l ^ s)
    rw [homologyMap_id, LinearMap.id_apply, hγ] at htop
    rw [hγ]
    exact htop
  rw [ht] at he
  refine bigJFixed_shifted_polynomial P f hf s tr hinj _ ?_
  intro i hi
  exact (htr X p v z w i).trans ((h i hi).trans
    (congrArg (fun r => f (P.coeff (s-i)) * r) he.symm))

end HodgeAtoms
