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

/-- With any fixed word of earlier insertions, the last test is additive and
polynomial scalars act by their Laurent images. -/
theorem bigJFixed_weightedTest (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type)))
    (w : Polynomial (OrdinaryCohomologyRing A ℂ)) :
    letI : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∃ P : B →+ Laur, (∀ p : Λ, ∀ x : B, P (p • x) = p.toLaurent * P x) ∧
      ∀ x, P x = bigJFixed_componentScalar A z (w * (borelTrivialActionPolynomialEquiv A tr).symm
        (borelCohomologyRingPullback (R := ℂ) g hg x)) := by
  let : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  let f := fun x => bigJFixed_componentScalar A z (w * (borelTrivialActionPolynomialEquiv A tr).symm
    (borelCohomologyRingPullback (R := ℂ) g hg x))
  obtain ⟨ha,hs⟩ := bigJFixed_component_polynomial A z
  have hadd (x y : B) : f (x+y) = f x + f y := by
    unfold f
    rw [map_add, map_add, mul_add, ha]
  have hz : f 0 = 0 := by simpa using (hadd 0 0).symm
  refine ⟨⟨⟨f,hz⟩,hadd⟩,?_,fun _ => rfl⟩
  intro p x
  change f (p • x) = p.toLaurent * f x
  unfold f
  let H := OrdinaryCohomologyRing A ℂ
  have hc : Commute (p.map (algebraMap ℂ H)) w := by
    induction p using Polynomial.induction_on' with
    | add x y hx hy => rw [Polynomial.map_add]; exact hx.add_left hy
    | monomial n x =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, ← Polynomial.algebraMap_apply]
      exact Commute.mul_left (Algebra.commutes x w) ((Polynomial.commute_X w).pow_left n)
  rw [bigJFixed_pull_scalars A tr g hg, ← mul_assoc, ← hc.eq, mul_assoc, hs]

end HodgeAtoms
