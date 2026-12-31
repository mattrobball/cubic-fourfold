module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section
open AlgebraicTopology.Singular CategoryTheory LaurentPolynomial
open scoped TensorProduct DirectSum
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

/-- Pair a lifted total class with a monomial test by extending its ordinary
mixed pairing and multiplying by the given power of the Laurent variable. -/
theorem bigJFixed_componentMonomial (M : TopCat.{0})
    (z : ⨁ i : ℕ, ↥(Homology ℚ M i)) (n : ℕ) (a : OrdinaryCohomologyRing M ℂ) :
    let lift := DirectSum.lmap (fun i : ℕ =>
      TensorProduct.mk ℚ Laur (Homology ℚ M i : Type) 1)
    bigJFixed_componentScalar M (lift z) (Polynomial.monomial n a) =
      C (totalMixedKroneckerPairing ℂ M a z) * T (n : ℤ) := by
  intro lift
  obtain ⟨P,hP⟩ := bigJFixed_component_linear M (Polynomial.monomial n a)
  rw [← hP]
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, add_mul]
  | of i x =>
    rw [hP]
    change bigJFixed_componentScalar M
      (lift (DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ M j)) i x)) _ = _
    unfold lift
    rw [DirectSum.lmap_lof]
    have h := totalMixedKroneckerPairing_lof_snd ℂ M i x a
    change totalMixedKroneckerPairing ℂ M a (DirectSum.of _ i x) =
      mixedKroneckerPairing ℂ M i (a i) x at h
    rw [h]
    ext k
    refine (bigJFixed_single_scalar M i x (Polynomial.monomial n a) k).trans ?_
    rw [ ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.toLaurent_C_mul_X_pow, coeff_C_mul_T, coeff_C_mul_T]
    split <;> simp

end HodgeAtoms
