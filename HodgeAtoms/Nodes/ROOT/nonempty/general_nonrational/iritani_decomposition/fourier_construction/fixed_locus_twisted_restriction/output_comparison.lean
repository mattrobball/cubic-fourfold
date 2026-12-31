module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_test.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_restriction

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR

/-- A scalar identity with a supported ambient last insertion suffices for
equality after restriction and raising the last index with the two metrics. -/
theorem bigJFixed_output_comparison (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    {κ M : Type} [Fintype κ] [AddCommGroup M] [Module (Polynomial ℂ) M]
    (b : κ → M) (bd : κ → M) (res : M → Polynomial (CohomologyRing F))
    (supported : M → Prop)
    (hin : ∀ i, ∃ c : κ → Polynomial ℂ,
      (∀ j l, (c j).coeff l = cohomologyForm F (φ i * (res (bd j)).coeff l)) ∧
      supported (∑ j, c j • b j) ∧
      (res (∑ j, c j • b j)).toLaurent =
        LaurentPolynomial.C (φ i) * gradedBundleEquivariantEulerClass F W V)
    {R : Type} [Ring R] [Algebra ℂ R] (a : LaurentPolynomial ℂ →ₐ[ℂ] R)
    (left : κ → R) (entry : κ → R ⊗[ℂ] CohomologyRing F)
    (he : ∀ j, entry j =
      ∑ᶠ l : ℤ, (left j * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (res (bd j)).toLaurent.coeff l)
    {U : Type} (s : Finset U) (r : U → I) (right : U → R)
    (h : ∀ c : κ → Polynomial ℂ, supported (∑ j, c j • b j) →
      ∑ j, left j * a (c j).toLaurent = ∑ u ∈ s,
        a (TensorProduct.rid ℂ (LaurentPolynomial ℂ)
          ((φ.coord (r u)).lTensor (LaurentPolynomial ℂ)
            (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res (∑ j, c j • b j))))) * right u) :
    ∑ j, entry j = ∑ u ∈ s,
      TensorProduct.map ((LinearMap.mulRight ℂ (right u)).comp a.toLinearMap) LinearMap.id
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ (r u))) := by
  apply bigJFixed_stage_test φ
  intro i
  obtain ⟨c,hc,hs,hE⟩ := hin i
  rw [map_sum, map_sum]
  refine Eq.trans ?_ ((h c hs).trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [he]
    exact bigJFixed_test_restriction a (left j)
      ((cohomologyForm F).comp (LinearMap.mulLeft ℂ (φ i))) _ (c j) (hc j)
  · exact Finset.sum_congr rfl fun u _ =>
      (bigJFixed_test_euler F hw V φ (φ i) _ hE a (right u) (r u)).symm

end HodgeAtoms
