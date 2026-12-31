module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Polynomial ℂ

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
local notation "B" => BorelCohomologyRing Y ℂ

theorem bigJFixed_component_zero (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type)))
    (x : B) (hx : borelCohomologyRingPullback (R := ℂ) g hg x = 0) :
    bigJFixed_componentScalar A z ((borelTrivialActionPolynomialEquiv A tr).symm
      (borelCohomologyRingPullback (R := ℂ) g hg x)) = 0 := by
  obtain ⟨P,_,hP⟩ := bigJFixed_component_pull A tr g hg z
  rw [hx, ← map_zero (borelCohomologyRingPullback (R := ℂ) g hg), ← hP, map_zero]

theorem bigJFixed_component_trace (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type)))
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (tF : ∀ (t : ℂˣ) (v : F), t • v = v)
    (j : C(F,Y)) (hj : ∀ (t : ℂˣ) (v : F), j (t • v) = t • j v)
    (r : C(A,F)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v)
    (he : g = j.comp r) (J : OrdinaryCohomologyRing F ℂ → Laur) :
    let E := borelTrivialActionPolynomialEquiv F tF
    let L := fun u => bigJFixed_componentScalar A z ((borelTrivialActionPolynomialEquiv A tr).symm u)
    (∀ y, L (borelCohomologyRingPullback (R := ℂ) r hr (E (Polynomial.C y))) = J y) →
    ∀ x : B, let p := E.symm (borelCohomologyRingPullback (R := ℂ) j hj x)
      L (borelCohomologyRingPullback (R := ℂ) g hg x) =
        ∑ k ∈ p.support, LaurentPolynomial.T (k : ℤ) * J (p.coeff k) := by
  subst g
  intro E L hJ x p
  let : Module Λ (BorelCohomologyRing F ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  obtain ⟨P,hs,hP⟩ := bigJFixed_component_pull A tr r hr z
  rw [borelCohomologyRingPullback_comp j hj r hr hg]
  change L (borelCohomologyRingPullback (R := ℂ) r hr _) = _
  have hp : borelCohomologyRingPullback (R := ℂ) j hj x = E p := (E.apply_symm_apply _).symm
  have hP' (y) : L (borelCohomologyRingPullback (R := ℂ) r hr y) = P y := (hP y).symm
  rw [hp, hP']
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul (y) : E (Polynomial.C y * Polynomial.X ^ k) =
      (Polynomial.X ^ k : Λ) • E (Polynomial.C y) := by
    change _ = Polynomial.aeval (borelLambda F ℂ) (Polynomial.X ^ k : Λ) * _
    rw [← Polynomial.X_pow_mul_C, map_mul, map_pow, map_pow, Polynomial.aeval_X,
      show E Polynomial.X = _ from (borelTrivialActionPolynomialEquiv_spec F tF).2]
  rw [hmul, hs, ← hP', hJ, Polynomial.toLaurent_X_pow]

end HodgeAtoms
