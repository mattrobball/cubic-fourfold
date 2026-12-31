module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_test.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_restriction

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR

local notation "Laur" => LaurentPolynomial ℂ

/-- A fixed coordinate of a supported insertion can be computed by
restricting each term. The sign follows the parity of that coordinate. -/
theorem bigJFixed_signed_restriction {I κ M H : Type} [Fintype κ]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [Ring H] [Algebra ℂ H]
    (φ : Module.Basis I ℂ H) (b : κ → M) (res : M →+ Polynomial H)
    (hr : ∀ (p : Polynomial ℂ) (x : M), res (p • x) = p.map (algebraMap ℂ H) * res x)
    (δ : κ → ℕ) (deg : I → ℕ) (r : I)
    (c : κ → Polynomial ℂ) :
    let coord := fun x => TensorProduct.rid ℂ Laur
      ((φ.coord r).lTensor Laur (TauCeti.toLaurentTensor ℂ H (res x)))
    (∀ j, deg r % 2 ≠ δ j % 2 → coord (b j) = 0) →
    ∑ j, (-1 : Laur) ^ δ j * coord (b j) * (c j).toLaurent =
      coord (∑ j, c j • b j) * (-1 : Laur) ^ deg r := by
  intro coord parity
  let f := (TensorProduct.rid ℂ Laur).toLinearMap.comp ((φ.coord r).lTensor Laur)
  have hs (a : Laur) (t : Laur ⊗[ℂ] H) : f ((a ⊗ₜ[ℂ] (1 : H)) * t) = a * f t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | tmul g z => simp [f, Algebra.TensorProduct.tmul_mul_tmul]
  change _ = f (TauCeti.toLaurentTensor ℂ H (res _)) * _
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : TauCeti.toLaurentTensor ℂ H ((c j).map (algebraMap ℂ H)) =
      (c j).toLaurent ⊗ₜ[ℂ] (1 : H) := by simp
  rw [hr, map_mul, hc, hs]
  change _ = ((c j).toLaurent * coord (b j)) * _
  by_cases h : deg r % 2 = δ j % 2
  · have he : (-1 : Laur)^deg r = (-1 : Laur)^δ j := by
      rw [← Nat.mod_add_div (deg r) 2, ← Nat.mod_add_div (δ j) 2, pow_add, pow_add,
        pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, h]
    rw [he]
    ac_rfl
  · rw [parity j h, mul_zero, mul_zero, zero_mul, zero_mul]

/-- The signed ambient dual metric restricted at both ends is the
ordinary dual metric multiplied by the normal Euler class. -/
theorem bigJFixed_branch_contraction (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    {κ M : Type} [Fintype κ] [AddCommGroup M] [Module (Polynomial ℂ) M]
    (b : κ → M) (bd : κ → M) (res : M →+ Polynomial (CohomologyRing F))
    (hr : ∀ (p : Polynomial ℂ) (x : M),
      res (p • x) = p.map (algebraMap ℂ (CohomologyRing F)) * res x)
    (hin : ∀ i, ∃ c : κ → Polynomial ℂ,
      (∀ j l, (c j).coeff l = cohomologyForm F (φ i * (res (bd j)).coeff l)) ∧
      (res (∑ j, c j • b j)).toLaurent =
        LaurentPolynomial.C (φ i) * gradedBundleEquivariantEulerClass F W V)
    (δ : κ → ℕ) (deg : I → ℕ) (r t : I) :
    let coord := fun x i => TensorProduct.rid ℂ Laur
      ((φ.coord i).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
    (∀ j, deg r % 2 ≠ δ j % 2 → coord (b j) r = 0) →
    ∑ j, (-1 : Laur)^δ j * coord (b j) r * coord (bd j) t =
      (-1 : Laur)^deg r * TensorProduct.rid ℂ Laur ((φ.coord t).lTensor Laur
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ r))) := by
  intro coord parity
  let left := fun j => (-1 : Laur)^δ j * coord (b j) r
  let entry := fun j => ∑ᶠ l : ℤ, (left j * LaurentPolynomial.T l) ⊗ₜ[ℂ]
    (res (bd j)).toLaurent.coeff l
  have he := bigJFixed_output_comparison F hw V φ b bd res (fun _ => True)
    (fun i => (hin i).imp fun _ h => ⟨h.1, trivial, h.2⟩)
    (AlgHom.id ℂ Laur) left entry (fun _ => rfl)
    (Finset.univ : Finset Unit) (fun _ => r) (fun _ => (-1 : Laur)^deg r) (by
      intro c _
      simp only [Fintype.sum_unique]
      exact bigJFixed_signed_restriction φ b res hr δ deg r c parity)
  simp only [Fintype.sum_unique] at he
  let f := (TensorProduct.rid ℂ Laur).toLinearMap.comp ((φ.coord t).lTensor Laur)
  have hh (a : Laur) (z : Laur ⊗[ℂ] CohomologyRing F) :
      f (TensorProduct.map ((LinearMap.mulRight ℂ a).comp (AlgHom.id ℂ Laur).toLinearMap)
        LinearMap.id z) = a * f z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
    | tmul g z => simp [f, mul_comm g a]
  have h := congrArg f he
  rw [map_sum, hh] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  let p := res (bd j)
  change left j * f (TauCeti.toLaurentTensor ℂ (CohomologyRing F) p) =
    f (∑ᶠ l : ℤ, (left j * LaurentPolynomial.T l) ⊗ₜ[ℂ] p.toLaurent.coeff l)
  rw [finsum_eq_sum_of_support_subset _ (s := p.toLaurent.coeff.support) ?_]
  · conv_lhs => rw [p.as_sum_support]
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.sum_map, map_sum, map_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = f ((left j * LaurentPolynomial.T (l : ℤ)) ⊗ₜ[ℂ] p.toLaurent.coeff (l : ℤ))
    rw [LaurentPolynomial.coeff_toLaurent_natCast]
    simp [f]
  · intro l hl
    exact Finsupp.mem_support_iff.mpr (fun hz => hl (by simp only [hz, TensorProduct.tmul_zero]))

end HodgeAtoms
