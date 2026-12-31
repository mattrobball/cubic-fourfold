module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.scalar_central
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.coordinates_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Coefficient formulas for Laurent cone-bulk operators in their actual presentation: `z∂_z`
multiplies the `(q, mb, j, t)` coefficient by `j`, the weight-zero curve derivation by `χ q`,
multiplication by `z` shifts `j` down by one, the coefficients separate points and `z` is not a
zero divisor. -/
theorem laurentConeBulk_operator_coefficients
    {T : Type} [Ring T] [Algebra ℂ T] [τ : TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) :
    ∃ (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA),
      letI hComm : CommRing laur.1 := laur.2.1
      letI hAlg : Algebra ℂ laur.1 := laur.2.2.1
      ∃ (degC : C →+ ℤ) (wt : C →+ ℝ)
      (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
        laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
      (e' : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : T) (q : C)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
        laur.presentation.coefficient j t
            (coneBulkCoefficient data q mb (e' (ops.zEuler x))) =
          (j : ℂ) * laur.presentation.coefficient j t
            (coneBulkCoefficient data q mb (e' x))) ∧
      (∀ (χ : C →+ ℂ) (x : T) (q : C)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
        laur.presentation.coefficient j t
            (coneBulkCoefficient data q mb (e' (ops.curveDerivation χ 0 x))) =
          χ q * laur.presentation.coefficient j t
            (coneBulkCoefficient data q mb (e' x))) ∧
      (∀ (x : T) (q : C)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
        laur.presentation.coefficient j t
            (coneBulkCoefficient data q mb (e' (z * x))) =
          if j = 0 then 0 else
            laur.presentation.coefficient (j - 1) t
              (coneBulkCoefficient data q mb (e' x))) ∧
      (∀ x : T, (∀ (q : C)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
        laur.presentation.coefficient j t
          (coneBulkCoefficient data q mb (e' x)) = 0) → x = 0) ∧
      (∀ a₀ : T, z * a₀ = 0 → a₀ = 0) := by
  classical
  obtain ⟨degA, hdegA, laur, -, degC, wt, -, data, -, s_map, cfun, hc_eq, hcoords,
    hs_s, -, -, hEclause, -, hcurveclause⟩ := ops.actual
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨e₀, he, hes, hez, heQ, heb, hescal⟩ :=
    laurentConeBulk_coordinates_equiv degA laur C degC wt d data (AlgCat.of ℂ T) τ z a Q b
      hcoords s_map hs_s
  let e' : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data := e₀
  have hcfun : ∀ (j : ℕ) (k : ℤ) (f : laur.1),
      cfun j k f = laur.presentation.coefficient j k f := fun j k f => by rw [hc_eq]
  -- `z∂_z` on Laurent scalars.
  obtain ⟨φ, hφcoeff, hφgrade, hφuniq⟩ :=
    laurent_diagonal_scalar_map laur.presentation (fun j _ => (j : ℂ)) (fun f => by
      obtain ⟨f', hf', -⟩ := hEclause f
      exact ⟨f', fun j k => by rw [← hcfun, hf', hcfun]⟩)
  have hEscal : ∀ f : laur.1, ops.zEuler (s_map f) = s_map (φ f) := by
    intro f
    obtain ⟨f', hf', h⟩ := hEclause f
    rw [h, hφuniq f f' (fun j k => by rw [← hcfun, hf', hcfun])]
  -- Weight-zero curve derivations kill Laurent scalars.
  have hDscal : ∀ (χ : C →+ ℂ) (f : laur.1), ops.curveDerivation χ 0 (s_map f) = 0 := by
    intro χ f
    obtain ⟨f', hf', h⟩ := hcurveclause χ 0 f
    have hf0 : f' = 0 := by
      apply laur.presentation.eq_zero_of_coefficient
      intro j k
      rw [← hcfun, hf', mul_zero, zero_mul]
    have hs0 : s_map 0 = 0 := by
      apply e'.injective
      have h0 := hescal 0
      rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero] at h0
      exact h0.trans (map_zero e').symm
    rw [h, hf0, hs0]
  have hEZ : ∀ (x : T) (q : C)
      (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
      laur.presentation.coefficient j t
          (coneBulkCoefficient data q mb (e' (ops.zEuler x))) =
        (j : ℂ) * laur.presentation.coefficient j t
          (coneBulkCoefficient data q mb (e' x)) := by
    intro x q mb j t
    have h := coneBulk_derivation_coefficient data e' he hes ops.zEuler
      ops.zEuler_continuous ops.zEuler_mul φ hφgrade (fun _ => 0) s_map Q b hescal heQ heb
      hEscal (fun c => by rw [ops.zEuler_Q, zero_smul]) ops.zEuler_b
      laur.presentation.coefficient (fun j _ => (j : ℂ)) (fun j t f => hφcoeff j t f) x q mb j t
    rwa [add_zero] at h
  have hD : ∀ (χ : C →+ ℂ) (x : T) (q : C)
      (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
      laur.presentation.coefficient j t
          (coneBulkCoefficient data q mb (e' (ops.curveDerivation χ 0 x))) =
        χ q * laur.presentation.coefficient j t
          (coneBulkCoefficient data q mb (e' x)) := by
    intro χ x q mb j t
    have h := coneBulk_derivation_coefficient data e' he hes (ops.curveDerivation χ 0)
      (ops.curveDerivation_continuous χ 0) (ops.curveDerivation_mul χ 0) 0
      (fun _ _ _ => Submodule.zero_mem _) χ s_map Q b hescal heQ heb
      (fun f => by
        rw [hDscal, LinearMap.zero_apply]
        apply e'.injective
        rw [map_zero]
        have h0 := hescal 0
        rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero] at h0
        exact h0.symm)
      (ops.curveDerivation_Q χ 0) (ops.curveDerivation_b χ 0)
      laur.presentation.coefficient (fun _ _ => 0)
      (fun j t f => by rw [LinearMap.zero_apply, map_zero, zero_mul]) x q mb j t
    rwa [zero_add] at h
  -- Multiplication by `z`.
  have hXs_mem : laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X) ∈
      laur.2.2.2.1 2 := by
    have hhom : ∀ (k : ℤ) (j : ℕ),
        ((LaurentPolynomial.C (Polynomial.X : Polynomial ℂ)).coeff k).coeff j ≠ 0 →
          (j : ℤ) * 2 + k * degA = 2 := by
      intro k j hne
      rw [show LaurentPolynomial.C (Polynomial.X : Polynomial ℂ) =
        LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T 0 by simp,
        LaurentPolynomial.coeff_C_mul_T] at hne
      by_cases hk : (0 : ℤ) = k
      · rw [if_pos hk, Polynomial.coeff_X] at hne
        by_cases hj : 1 = j
        · subst hj hk; simp
        · rw [if_neg hj] at hne
          exact absurd rfl hne
      · rw [if_neg hk] at hne
        exact absurd (Polynomial.coeff_zero j) hne
    rw [laur.presentation.polynomialMap_eq _ ⟨_, hhom⟩]
    exact Subtype.coe_prop _
  have hzcoeff : ∀ (x : T) (q : C)
      (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
      laur.presentation.coefficient j t
          (coneBulkCoefficient data q mb (e' (z * x))) =
        if j = 0 then 0 else
          laur.presentation.coefficient (j - 1) t
            (coneBulkCoefficient data q mb (e' x)) := by
    intro x q mb j t
    letI : Ring (NatBulkSuperPolynomialAlgebra ℂ d) := Algebra.TensorProduct.instRing
    letI : Algebra ℂ (NatBulkSuperPolynomialAlgebra ℂ d) := Algebra.TensorProduct.instAlgebra
    letI : Ring (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instRing
    letI : Algebra ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instAlgebra
    letI : Ring ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d) :=
      Algebra.TensorProduct.instRing
    let c : (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d :=
      ((laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
        (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1
    have hc : ∀ p, c * p = p * c := by
      intro p
      induction p using TensorProduct.inductionOn with
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
      | tmul α bb =>
        simp only [c, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [mul_comm]
    have hz : e' (z * x) = e' x * degreewiseCompletionCanonicalMap data.quotData c := by
      have hz' : e' z = degreewiseCompletionCanonicalMap data.quotData c := hez
      rw [map_mul, hz']
      exact degreewiseCompletion_canonical_central data.quotData c hc (e' x)
    have hmul := coneBulkCoefficient_mul_scalar data q mb 2
      ⟨laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X), hXs_mem⟩ (e' x)
    have hmono := coefficient_polynomialMap_monomial_mul_general hdegA laur.presentation
      1 0 j t (coneBulkCoefficient data q mb (e' x))
    have hX : (LaurentPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 1) *
        LaurentPolynomial.T (0 : ℤ)) = LaurentPolynomial.C Polynomial.X := by simp
    rw [hX, sub_zero, mul_comm] at hmono
    rw [hz]
    refine (congrArg (laur.presentation.coefficient j t) hmul).trans (hmono.trans ?_)
    by_cases hj : j = 0
    · subst hj
      simp
    · rw [if_pos (by omega : 1 ≤ j), if_neg hj]
  have hsep : ∀ x : T, (∀ (q : C)
      (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ),
      laur.presentation.coefficient j t
        (coneBulkCoefficient data q mb (e' x)) = 0) → x = 0 := by
    intro x hx
    have h0 : e' x = 0 :=
      coneBulkCoefficient_separation data (e' x) fun q mb =>
        laur.presentation.eq_zero_of_coefficient _ fun j t => hx q mb j t
    exact e'.injective (h0.trans (map_zero e').symm)
  have hzInj : ∀ a₀ : T, z * a₀ = 0 → a₀ = 0 := by
    intro a₀ ha₀
    apply hsep
    intro q mb j t
    have h := hzcoeff a₀ q mb (j + 1) t
    rw [ha₀, map_zero, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel] at h
    rw [← h]
    have h0 : coneBulkCoefficient data q mb (0 : coneBulkCompletedAlgebra data) = 0 := by
      have := coneBulkCoefficient_mul_scalar data q mb 2
        ⟨0, Submodule.zero_mem _⟩ (0 : degreewiseBulkCoordinateCompletion data.quotData)
      simpa using this
    rw [h0, map_zero]
  exact ⟨degA, laur, degC, wt, data, e', hEZ, hD, hzcoeff, hsep, hzInj⟩

end HodgeAtoms
