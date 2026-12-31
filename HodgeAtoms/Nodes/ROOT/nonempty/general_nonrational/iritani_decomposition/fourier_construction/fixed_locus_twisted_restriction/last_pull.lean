module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Polynomial ℂ

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
local notation "B" => BorelCohomologyRing Y ℂ

/-- Weight the last insertion without moving any cohomology argument past another. -/
theorem bigJFixed_last_pull (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type)))
    (p : Polynomial (OrdinaryCohomologyRing A ℂ)) {N : ℕ} (b : Fin N → B) (c : Fin N → Λ) :
    letI : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    let res := fun y : B => (borelTrivialActionPolynomialEquiv A tr).symm
      (borelCohomologyRingPullback (R := ℂ) g hg y)
    (∑ i, bigJFixed_componentScalar A z (p * res (b i)) * (c i).toLaurent) =
      bigJFixed_componentScalar A z (p * res (∑ i, c i • b i)) := by
  let : Module Λ B := Module.compHom B (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro res
  let H := OrdinaryCohomologyRing A ℂ
  have hc (q : Λ) : Commute (q.map (algebraMap ℂ H)) p := by
    induction q using Polynomial.induction_on' with
    | add x y hx hy => rw [Polynomial.map_add]; exact hx.add_left hy
    | monomial n x =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, ← Polynomial.algebraMap_apply]
      exact Commute.mul_left (Algebra.commutes x p) ((Polynomial.commute_X p).pow_left n)
  obtain ⟨ha,hs⟩ := bigJFixed_component_polynomial A z
  let f := bigJFixed_componentScalar A z
  have hz : f 0 = 0 := by simpa using (ha 0 0).symm
  let P : Polynomial H →+ Laur := ⟨⟨f,hz⟩,ha⟩
  change _ = P (p * res _)
  unfold res
  rw [map_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bigJFixed_pull_scalars A tr g hg, ← mul_assoc, ← (hc (c i)).eq, mul_assoc, mul_comm]
  exact (hs _ _).symm

end HodgeAtoms
