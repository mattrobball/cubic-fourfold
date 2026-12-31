module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_polynomial_generators_adjoin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_raw_polynomial_generators.api
import Mathlib.Algebra.Polynomial.AlgebraMap

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- In a raw cone-bulk tensor algebra, a Leibniz operator composed with an
algebra map that kills the scalar images of elements of `S₀`, all curve
monomials and all bulk generators also kills every pure tensor
`(s ⊗ m) ⊗ b` with `s ∈ S₀`. -/
@[blueprint "zfree_tensor_euler_zero"]
theorem leibniz_apply_algHom_tmul_eq_zero_of_scalar_curve_bulk
    {S : Type} [CommRing S] [Algebra ℂ S] {M : Type} [AddCommMonoid M]
    {d : {a : ℕ // 0 < a} → ℕ} (S₀ : Submodule ℂ S)
    {A : Type} [Ring A] [Algebra ℂ A]
    (Φ : ((S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d) →ₐ[ℂ] A)
    (D : A →ₗ[ℂ] A)
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y)
    (hscalar : ∀ s ∈ S₀, D (Φ ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0)
    (hcurve : ∀ c : M, D (Φ (((1 : S) ⊗ₜ[ℂ]
      AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))) = 0)
    (hbulk : ∀ k : {k : ℕ // 0 < k}, D (Φ (((1 : S) ⊗ₜ[ℂ]
      (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) = 0)
    (s : S) (hs : s ∈ S₀) (m : AddMonoidAlgebra ℂ M)
    (b : NatBulkSuperPolynomialAlgebra ℂ d) :
    D (Φ ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)) = 0 := by
  have hE : ∀ x y : ((S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
        NatBulkSuperPolynomialAlgebra ℂ d),
      D (Φ (x * y)) = Φ x * D (Φ y) + D (Φ x) * Φ y := by
    intro x y
    rw [map_mul, hD]
  have hD1 : D 1 = 0 := by
    have h11 := hD (1 : A) 1
    simp only [mul_one, one_mul] at h11
    have h2 : D 1 + D 1 = D 1 + 0 := by
      rw [add_zero]
      exact h11.symm
    exact add_left_cancel h2
  let Tgen : Set A :=
    {Φ (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))} ∪
    Set.range (fun c : M => Φ (((1 : S) ⊗ₜ[ℂ]
      AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
      (1 : NatBulkSuperPolynomialAlgebra ℂ d))) ∪
    Set.range (fun k : {n : ℕ // 0 < n} => Φ (((1 : S) ⊗ₜ[ℂ]
      (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k))
  have hTker : ∀ y ∈ Algebra.adjoin ℂ Tgen, D y = 0 := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with (hy | ⟨c, rfl⟩) | ⟨k, rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hy
        have hin : ((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) =
            (1 : S ⊗[ℂ] AddMonoidAlgebra ℂ M) := by
          rw [Algebra.TensorProduct.one_def]
        have h1eq : (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ]
            (1 : NatBulkSuperPolynomialAlgebra ℂ d)) =
            (1 : ((S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
              NatBulkSuperPolynomialAlgebra ℂ d)) := by
          rw [hin]
          exact Algebra.TensorProduct.one_def.symm
        have hΦ1 : Φ (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ]
            (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = 1 := by
          rw [h1eq]
          exact Φ.map_one'
        rw [hΦ1]
        exact hD1
      · exact hcurve c
      · exact hbulk k
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
    | add x y _ _ hx hy =>
      rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy =>
      rw [hD, hx, hy]
      simp
  let C := AddMonoidAlgebra ℂ M
  let P := ((S ⊗[ℂ] C) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
  let Ppoly := ((Polynomial ℂ ⊗[ℂ] C) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
  let evaluateLeft : (Polynomial ℂ ⊗[ℂ] C) →ₐ[ℂ] (S ⊗[ℂ] C) :=
    Algebra.TensorProduct.map (Polynomial.aeval (1 : S)) (AlgHom.id ℂ C)
  let evaluate : Ppoly →ₐ[ℂ] P :=
    Algebra.TensorProduct.map evaluateLeft
      (AlgHom.id ℂ (NatBulkSuperPolynomialAlgebra ℂ d))
  have hevaluate (p : Polynomial ℂ) (m : C)
      (b : NatBulkSuperPolynomialAlgebra ℂ d) :
      evaluate ((p ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) =
        ((Polynomial.aeval (1 : S) p ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) := by
    calc
      _ = evaluateLeft (p ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b :=
        Algebra.TensorProduct.map_tmul evaluateLeft (AlgHom.id ℂ _) (p ⊗ₜ[ℂ] m) b
      _ = _ := congrArg (fun a : S ⊗[ℂ] C => a ⊗ₜ[ℂ] b)
        (Algebra.TensorProduct.map_tmul (Polynomial.aeval (1 : S)) (AlgHom.id ℂ C) p m)
  have hpoly : ∀ x : Ppoly, Φ (evaluate x) ∈ Algebra.adjoin ℂ Tgen := by
    have hgen : Algebra.adjoin ℂ (coneBulkRawPolynomialGenerators ℂ M d) ≤
        (Algebra.adjoin ℂ Tgen).comap (Φ.comp evaluate) := by
      apply Algebra.adjoin_le
      intro x hx
      apply (Subalgebra.mem_comap _ _ x).2
      change Φ (evaluate x) ∈ Algebra.adjoin ℂ Tgen
      rw [coneBulkRawPolynomialGenerators_mem] at hx
      rcases hx with (rfl | ⟨c, rfl⟩) | ⟨k, rfl⟩
      · rw [hevaluate, Polynomial.aeval_X]
        exact Algebra.subset_adjoin (Or.inl (Or.inl (Set.mem_singleton _)))
      · rw [hevaluate, Polynomial.aeval_one]
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
      · rw [hevaluate, Polynomial.aeval_one]
        exact Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)
    rw [coneBulkPolynomialGeneratorsAdjoin ℂ M d] at hgen
    intro x
    exact hgen (Algebra.mem_top (R := ℂ) (x := x))
  have hr : ∀ (m : AddMonoidAlgebra ℂ M) (b : NatBulkSuperPolynomialAlgebra ℂ d),
      D (Φ (((1 : S) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)) = 0 := by
    intro m b
    have hm := hpoly (((1 : Polynomial ℂ) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)
    change Φ (evaluate (((1 : Polynomial ℂ) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)) ∈
      Algebra.adjoin ℂ Tgen at hm
    rw [hevaluate, Polynomial.aeval_one] at hm
    exact hTker _ hm
  have hfactor : (((s ⊗ₜ[ℂ] (1 : C)) ⊗ₜ[ℂ]
        (1 : NatBulkSuperPolynomialAlgebra ℂ d)) *
      (((1 : S) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)) = (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [← hfactor, hE, hr m b, hscalar s hs]
  simp

end HodgeAtoms.BlowupCoefficientRings
