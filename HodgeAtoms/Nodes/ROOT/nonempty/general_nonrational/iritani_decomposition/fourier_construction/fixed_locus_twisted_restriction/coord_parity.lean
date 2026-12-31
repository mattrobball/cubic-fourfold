module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public section
namespace HodgeAtoms
open QRR CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the fixed locus has no Laurent coordinates of opposite parity. -/
theorem bigJFixed_coord_parity (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (t : ∀ (g : ℂˣ) (x : ComplexPoint F.over), g • x = x)
    (f : C(ComplexPoint F.over,Y))
    (hf : ∀ (g : ℂˣ) (x : ComplexPoint F.over), f (g • x) = g • f x)
    {ν : Type} [Fintype ν] (φ : Module.Basis ν ℂ (CohomologyRing F)) (deg : ν → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (x : BorelCohomologyRing Y ℂ) (k : ℕ) (hk : ∀ j, x j ≠ 0 → j % 2 = k % 2)
    (r : ν) (hr : deg r % 2 ≠ k % 2) :
    let p := (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) t).symm
      (borelCohomologyRingPullback (R := ℂ) f hf x)
    TensorProduct.rid ℂ (LaurentPolynomial ℂ) ((φ.coord r).lTensor (LaurentPolynomial ℂ)
      (TauCeti.toLaurentTensor ℂ (CohomologyRing F) p)) = 0 := by
  classical
  let θ : CohomologyRing F →ₗ[ℂ] CohomologyRing F :=
    (ordinaryCohomologyParity (ComplexPoint F.over)).toLinearMap
  have hθ : ∀ j, ∀ y ∈ DirectSum.summand ℂ (cohomologyPart F) j,
      θ y = (-1 : ℂ)^j • y := by
    intro j y hy
    rw [DirectSum.summand_def] at hy
    obtain ⟨a,rfl⟩ := hy
    exact ordinaryCohomologyParity_of (ComplexPoint F.over) j a
  dsimp only
  rw [← DirectSum.sum_support_of x, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  let y : BorelCohomologyRing Y ℂ := DirectSum.of _ j (x j)
  let p : Polynomial (CohomologyRing F) :=
    (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) t).symm
      (borelCohomologyRingPullback (R := ℂ) f hf y)
  have hc (l : ℕ) : φ.coord r (p.coeff l) = 0 := by
    have he : θ (p.coeff l) = (-1 : ℂ)^j • p.coeff l :=
      bigJFixed_restrict_parity t f hf y j (fun i hi => DirectSum.of_eq_of_ne _ _ _ hi) l
    have eq := QRR.repr_parity hθ φ deg hφ (p.coeff l) r
    rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul] at eq
    by_contra hn
    have hs := mul_right_cancel₀ (show φ.repr (p.coeff l) r ≠ 0 from hn) eq
    rw [QRR.neg_one_pow_eq_iff, Nat.odd_iff, Nat.odd_iff] at hs
    have hj' := hk j (DFinsupp.mem_support_iff.mp hj)
    omega
  change TensorProduct.rid ℂ (LaurentPolynomial ℂ) ((φ.coord r).lTensor (LaurentPolynomial ℂ)
    (TauCeti.toLaurentTensor ℂ (CohomologyRing F) p)) = 0
  rw [← Polynomial.sum_monomial_eq p, Polynomial.sum_def, map_sum, map_sum, map_sum]
  exact Finset.sum_eq_zero fun l _ => by simp [hc l]

end HodgeAtoms
