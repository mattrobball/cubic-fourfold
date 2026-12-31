module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weighted_curve_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_scalar_multiplier_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.laurent_derivation_rigidity

public section

open CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "Raw[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- The `z`-Euler derivation on a presented Laurent cone-and-bulk completion multiplies the
coefficient of `z^p a^n` in the `(c, mb)` coefficient by `p`. -/
theorem LaurentConeBulkOperators.laurentCoefficient_zEuler
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data)
      (c : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (x : A) (p : ℕ) (n : ℤ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient data c mb
          ((eqToIso h).toAlgEquiv (ops.zEuler x))) =
        (p : ℂ) *
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient data c mb
            ((eqToIso h).toAlgEquiv x)) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h c mb x p n
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  have he : ∀ y, (eqToIso h).toAlgEquiv y = y := fun _ => rfl
  rw [he, he]
  obtain ⟨Ez, Ea, hEzmul, -, hEzgr, -, hEzco, -⟩ :=
    laurentScalarMultiplierDerivation_exists degA laur
  have hEzco' : ∀ (j : ℕ) (k : ℤ) (f : laur.1),
      laur.presentation.coefficient j k (Ez f) =
        (j : ℂ) * laur.presentation.coefficient j k f := hEzco
  have hformC : ∀ (j : ℕ) (k : ℤ),
      (((LaurentPolynomial.C Polynomial.X).coeff k).coeff j) =
        if k = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
    intro j k
    by_cases hj : j = 1 <;> by_cases hk : k = 0 <;>
      simp [hj, hk, Polynomial.coeff_X, eq_comm]
  have hformT : ∀ (j : ℕ) (k : ℤ),
      ((((LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))).coeff k).coeff j) =
        if k = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
    intro j k
    by_cases hj : j = 0 <;> by_cases hk : k = 1 <;>
      simp [hj, hk, Polynomial.coeff_one, eq_comm]
  have hzcoef : ∀ (j : ℕ) (k : ℤ),
      laur.presentation.coefficient j k
        (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
        if k = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
    intro j k
    rw [coefficient_polynomialMap hdegA laur.presentation
      (LaurentPolynomial.C Polynomial.X) j k, hformC j k]
  have hacoef : ∀ (j : ℕ) (k : ℤ),
      laur.presentation.coefficient j k
        (laur.presentation.polynomialMap (LaurentPolynomial.T 1)) =
        if k = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
    intro j k
    rw [coefficient_polynomialMap hdegA laur.presentation
      (LaurentPolynomial.T 1) j k, hformT j k]
  have hEz_z : Ez (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
      laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X) := by
    apply sub_eq_zero.mp
    apply laur.presentation.eq_zero_of_coefficient
    intro j k
    rw [map_sub, hEzco', hzcoef]
    by_cases hjk : k = 0 ∧ j = 1
    · simp [hjk]
    · simp [hjk]
  have hEz_a : Ez (laur.presentation.polynomialMap (LaurentPolynomial.T 1)) = 0 := by
    apply laur.presentation.eq_zero_of_coefficient
    intro j k
    rw [hEzco', hacoef]
    by_cases hjk : k = 1 ∧ j = 0
    · simp [hjk]
    · simp [hjk]
  have hscalar : ∀ s : laur.1,
      ops.zEuler (degreewiseCompletionCanonicalMap data.quotData
        (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) :
          Raw[ℂ, laur.1, C, d]))) =
      degreewiseCompletionCanonicalMap data.quotData
        (((Ez s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) :
          Raw[ℂ, laur.1, C, d])) := by
    intro s
    let : Ring BulkPoly[ℂ, d] := Algebra.TensorProduct.instRing
    let : Algebra ℂ BulkPoly[ℂ, d] := Algebra.TensorProduct.instAlgebra
    let : Ring (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instRing
    let : Algebra ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) :=
      Algebra.TensorProduct.instAlgebra
    let : Ring Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instRing
    let : Algebra ℂ Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instAlgebra
    let can : Raw[ℂ, laur.1, C, d] →ₐ[ℂ] degreewiseBulkCoordinateCompletion data.quotData :=
      degreewiseCompletionCanonicalMap data.quotData
    let t : laur.1 →ₗ[ℂ] Raw[ℂ, laur.1, C, d] :=
      (TensorProduct.mk ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) BulkPoly[ℂ, d]).flip 1 ∘ₗ
        (TensorProduct.mk ℂ laur.1 (AddMonoidAlgebra ℂ C)).flip 1
    have ht : ∀ u : laur.1, t u =
        (u ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) := fun _ => rfl
    have htmul : ∀ u v : laur.1, can (t (u * v)) = can (t u) * can (t v) := by
      intro u v
      rw [← map_mul can, ht, ht, ht, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
    change ops.zEuler (can (t s)) = can (t (Ez s))
    refine sub_eq_zero.mp (coneBulkCoefficient_separation data _ (fun c mb => ?_))
    let ψ : laur.1 →ₗ[ℂ] laur.1 :=
      coneBulkCoefficient data c mb ∘ₗ
        (ops.zEuler ∘ₗ can.toLinearMap ∘ₗ t - can.toLinearMap ∘ₗ t ∘ₗ Ez)
    have hψ : ∀ u, ψ u = coneBulkCoefficient data c mb
        (ops.zEuler (can (t u)) - can (t (Ez u))) := fun _ => rfl
    have hR : ∀ (v : laur.1) (x : degreewiseBulkCoordinateCompletion data.quotData),
        coneBulkCoefficient data c mb (x * can (t v)) =
          coneBulkCoefficient data c mb x * v :=
      fun v x => (coneBulkCoefficient_scalar_both data c mb v x).2
    have hL : ∀ (u : laur.1) (x : degreewiseBulkCoordinateCompletion data.quotData),
        coneBulkCoefficient data c mb (can (t u) * x) =
          u * coneBulkCoefficient data c mb x :=
      fun u x => (coneBulkCoefficient_scalar_both data c mb u x).1
    have hleib : ∀ u v : laur.1, ψ (u * v) = ψ u * v + u * ψ v := by
      intro u v
      have h : ops.zEuler (can (t (u * v))) - can (t (Ez (u * v))) =
          (ops.zEuler (can (t u)) - can (t (Ez u))) * can (t v) +
            can (t u) * (ops.zEuler (can (t v)) - can (t (Ez v))) := by
        rw [htmul, ops.zEuler_mul, hEzmul, map_add, map_add, htmul, htmul, sub_mul,
          mul_sub]
        abel
      rw [hψ, h, map_add, hR, hL, ← hψ, ← hψ]
    obtain ⟨hzg, hag⟩ := laurentConeBulkGenerators_z_a degA laur C degC wt d data
    have hzg_t : (laurentConeBulkGenerators degA laur C degC wt d data).1 =
        can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.C Polynomial.X))) := hzg
    have hag_t : (laurentConeBulkGenerators degA laur C degC wt d data).2.1 =
        can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.T 1))) := hag
    have hψz : ψ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.C Polynomial.X)) = 0 := by
      have h : ops.zEuler (can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.C Polynomial.X)))) =
          can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
            (LaurentPolynomial.C Polynomial.X))) := by
        rw [← hzg_t]
        exact ops.zEuler_z
      have h' : Ez (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.C Polynomial.X)) =
          LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
            (LaurentPolynomial.C Polynomial.X) := hEz_z
      rw [hψ, h, h', sub_self, map_zero]
    have hψa : ψ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.T 1)) = 0 := by
      have h : ops.zEuler (can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.T 1)))) = 0 := by
        rw [← hag_t]
        exact ops.zEuler_a
      have h' : Ez (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.T 1)) = 0 := hEz_a
      rw [hψ, h, h', map_zero, map_zero, sub_zero, map_zero]
    exact laurentDerivation_eq_zero_of_kills_z_a degA hdegA laur ψ hleib hψz hψa s
  have hmain := coneBulk_derivation_coefficient data
    (AlgEquiv.refl (R := ℂ) (A₁ := degreewiseBulkCoordinateCompletion data.quotData))
    continuous_id continuous_id ops.zEuler ops.zEuler_continuous ops.zEuler_mul Ez hEzgr
    (fun _ : C => (0 : ℂ))
    (fun f => degreewiseCompletionCanonicalMap data.quotData
      (((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]))))
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2
    (fun _ => rfl)
    (fun c => laurentConeBulkGenerators_curve degA laur C degC wt d data c)
    (fun k => laurentConeBulkGenerators_bulk degA laur C degC wt d data k)
    hscalar
    (fun c => by simpa using ops.zEuler_Q c)
    (fun k => ops.zEuler_b k)
    laur.presentation.coefficient (fun j _ => (j : ℂ))
    (fun j t f => hEzco' j t f)
    x c mb p n
  simpa using hmain

end HodgeAtoms
