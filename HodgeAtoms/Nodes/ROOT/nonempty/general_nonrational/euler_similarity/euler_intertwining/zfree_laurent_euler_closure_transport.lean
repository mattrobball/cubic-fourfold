module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.zfree_continuous_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.zfree_tensor_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.zfree_scalar_euler

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- Transport along an equality of `ℂ`-algebras in `AlgCat`: if a continuous
Leibniz operator `D` on the first algebra kills the elements `a`, `Q c` and
`b k` that correspond, under the equality, to the explicit images under an
algebra map `Φ` of the `T 1` scalar, the curve monomials and the bulk
generators, then `D` kills every `y` whose transport to the second algebra
lies in the closure of the `Φ`-image of the parity pullback of the pure
tensor span of the `z`-free scalars. -/
@[blueprint "zfree_laurent_euler_closure_transport"]
theorem apply_eq_zero_of_heq_mem_closure_image
    (r : ℤ) {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {A B : AlgCat.{0} ℂ} (h : A = B)
    [τA : TopologicalSpace A] [τB : TopologicalSpace B] [T1Space B]
    (Φ : (((blowupLaurent ℂ r).1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d) →ₐ[ℂ] B)
    (D : A →ₗ[ℂ] A)
    (hDcont : Continuous D)
    (hDmul : ∀ x y : A, D (x * y) = D x * y + x * D y)
    (a : A) (Q : C → A) (b : {k : ℕ // 0 < k} → A)
    (hDa : D a = 0) (hDQ : ∀ c : C, D (Q c) = 0) (hDb : ∀ k, D (b k) = 0)
    (hτ : HEq τA τB)
    (ha : HEq a (Φ ((((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T 1)) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))))
    (hQ : HEq Q (fun c : C => Φ (((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))))
    (hb : HEq b (fun k : {k : ℕ // 0 < k} => Φ (((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
        (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)))
    (y : A)
    (hy : (CategoryTheory.eqToIso h).toAlgEquiv y ∈ closure (Φ ''
      ↑((coneBulkPureTensorSpan ℂ (blowupLaurent ℂ r).1 C d
          (blowupLaurentZFree ℂ r) ⊤).comap
        (TensorProduct.congr (LinearEquiv.refl ℂ ((blowupLaurent ℂ r).1 ⊗[ℂ]
            AddMonoidAlgebra ℂ C)) (bulkSuperParityEquiv ℂ d)).toLinearMap))) :
    D y = 0 := by
  subst h
  have hτeq : τA = τB := eq_of_heq hτ
  subst hτeq
  have haeq : a = Φ ((((blowupLaurent ℂ r).presentation.polynomialMap
        (LaurentPolynomial.T 1)) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d)) := eq_of_heq ha
  have hQeq : Q = fun c : C => Φ (((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d)) := eq_of_heq hQ
  have hbeq : b = fun k : {k : ℕ // 0 < k} => Φ (((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
        (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k) := eq_of_heq hb
  have hy' : y ∈ closure (Φ ''
      ↑((coneBulkPureTensorSpan ℂ (blowupLaurent ℂ r).1 C d
          (blowupLaurentZFree ℂ r) ⊤).comap
        (TensorProduct.congr (LinearEquiv.refl ℂ ((blowupLaurent ℂ r).1 ⊗[ℂ]
            AddMonoidAlgebra ℂ C)) (bulkSuperParityEquiv ℂ d)).toLinearMap)) := by
    simpa using hy
  have hD : ∀ x y : A, D (x * y) = x * D y + D x * y :=
    fun x y => (hDmul x y).trans (add_comm _ _)
  have hΦs_apply : ∀ s : (blowupLaurent ℂ r).1,
      (Φ.comp (Algebra.TensorProduct.includeLeft.comp
        Algebra.TensorProduct.includeLeft)) s =
        Φ ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          (1 : NatBulkSuperPolynomialAlgebra ℂ d)) := by
    intro s
    simp [Algebra.TensorProduct.includeLeft_apply]
  have hscalar : ∀ s ∈ blowupLaurentZFree ℂ r,
      D (Φ ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0 := by
    intro s hs
    have h1 : D ((Φ.comp (Algebra.TensorProduct.includeLeft.comp
          Algebra.TensorProduct.includeLeft))
        ((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T 1))) = 0 := by
      rw [hΦs_apply, ← haeq]
      exact hDa
    have hh := leibniz_apply_algHom_eq_zero_of_mem_blowupLaurentZFree r
      (Φ.comp (Algebra.TensorProduct.includeLeft.comp
        Algebra.TensorProduct.includeLeft)) D hD h1 s hs
    rwa [hΦs_apply] at hh
  have hcurve : ∀ c : C, D (Φ (((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0 := by
    intro c
    have hc := hDQ c
    rw [hQeq] at hc
    exact hc
  have hbulk : ∀ k : {k : ℕ // 0 < k}, D (Φ (((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
        (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) = 0 := by
    intro k
    have hk := hDb k
    rw [hbeq] at hk
    exact hk
  have hzero : ∀ (s : (blowupLaurent ℂ r).1), s ∈ blowupLaurentZFree ℂ r →
      ∀ (m : AddMonoidAlgebra ℂ C) (b' : NatBulkSuperPolynomialAlgebra ℂ d),
      D (Φ ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b')) = 0 :=
    fun s hs m b' => leibniz_apply_algHom_tmul_eq_zero_of_scalar_curve_bulk
      (blowupLaurentZFree ℂ r) Φ D hD hscalar hcurve hbulk s hs m b'
  exact apply_eq_zero_of_mem_closure_image_of_forall_pureTensor
    (blowupLaurentZFree ℂ r) D hDcont Φ.toLinearMap hzero hy'

end HodgeAtoms.BlowupCoefficientRings
