module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_test.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_restriction

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR

local notation "Laur" => LaurentPolynomial ℂ

/-- If the last-mark functional vanishes on the supported tests of the
chosen component, every signed dual coordinate of the arm vanishes there. -/
theorem bigJFixed_disjoint_moment (F : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    {N : ℕ} (δ : Fin N → ℕ) (deg : I → ℕ)
    (p : Fin N → Polynomial (CohomologyRing F)) (H : Fin N → Laur)
    (hz : ∀ r, ∃ c : Fin N → Polynomial ℂ,
      (∀ j l, (c j).coeff l = cohomologyForm F (φ r * (p j).coeff l)) ∧
      ∑ j, H j * (c j).toLaurent = 0) (t : I) :
    let coord := fun j => TensorProduct.rid ℂ Laur
      ((φ.coord t).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (p j)))
    (∀ j, deg t % 2 ≠ δ j % 2 → coord j = 0) →
    ∑ j, (-1 : Laur)^δ j * H j * coord j = 0 := by
  intro coord parity
  let entry := fun j => ∑ᶠ l : ℤ, (H j * LaurentPolynomial.T l) ⊗ₜ[ℂ]
    (p j).toLaurent.coeff l
  have hzero : ∑ j, entry j = 0 := by
    apply bigJFixed_stage_test φ
    intro r
    obtain ⟨c,hc,he⟩ := hz r
    rw [map_sum, map_zero, ← he]
    exact Finset.sum_congr rfl fun j _ =>
      bigJFixed_test_restriction (AlgHom.id ℂ Laur) (H j)
        ((cohomologyForm F).comp (LinearMap.mulLeft ℂ (φ r))) _ (c j) (hc j)
  let f := (TensorProduct.rid ℂ Laur).toLinearMap.comp ((φ.coord t).lTensor Laur)
  have h := congrArg f hzero
  rw [map_sum, map_zero] at h
  refine Eq.trans (b := (-1 : Laur)^deg t * ∑ j, f (entry j)) ?_ (by rw [h, mul_zero])
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : H j * coord j = f (entry j) := by
    let q := p j
    change H j * f (TauCeti.toLaurentTensor ℂ (CohomologyRing F) q) =
      f (∑ᶠ l : ℤ, (H j * LaurentPolynomial.T l) ⊗ₜ[ℂ] q.toLaurent.coeff l)
    rw [finsum_eq_sum_of_support_subset _ (s := q.toLaurent.coeff.support) ?_]
    · conv_lhs => rw [q.as_sum_support]
      rw [LaurentPolynomial.support_coeff_toLaurent, Finset.sum_map, map_sum, map_sum, map_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change _ = f ((H j * LaurentPolynomial.T (l : ℤ)) ⊗ₜ[ℂ] q.toLaurent.coeff (l : ℤ))
      rw [LaurentPolynomial.coeff_toLaurent_natCast]
      simp [f]
    · intro l hl
      exact Finsupp.mem_support_iff.mpr (fun hq => hl (by simp only [hq, TensorProduct.tmul_zero]))
  rw [← hc, mul_assoc]
  by_cases hd : deg t % 2 = δ j % 2
  · rw [← Nat.mod_add_div (deg t) 2, ← Nat.mod_add_div (δ j) 2, pow_add, pow_add,
      pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, hd]
  · simp only [parity j hd, mul_zero]

end HodgeAtoms
