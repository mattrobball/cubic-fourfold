module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_character_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.laurent_derivation_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_scalar_multiplier_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map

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

/-- On a graded Laurent completion of `ℂ[z][a, a⁻¹]` there is a derivation that preserves degrees,
kills `z`, multiplies `a` by `w`, and multiplies the coefficient of `z ^ j a ^ k` by `w k`. -/
theorem exists_weightedLaurentDerivation (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA) (w : ℂ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ φ : laur.1 →ₗ[ℂ] laur.1, (∀ f g : laur.1, φ (f * g) = φ f * g + f * φ g) ∧
      (∀ (n : ℤ) (x : laur.1), x ∈ laur.2.2.2.1 n → φ x ∈ laur.2.2.2.1 n) ∧
      (∀ (j : ℕ) (k : ℤ) (f : laur.1), laur.presentation.coefficient j k (φ f) =
        (w * k) * laur.presentation.coefficient j k f) ∧
      φ (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)) = 0 ∧
      φ (laur.presentation.polynomialMap (LaurentPolynomial.T 1)) =
        w • laur.presentation.polynomialMap (LaurentPolynomial.T 1) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨Ez, Ea, -, hmul, -, hgr, -, hco⟩ := laurentScalarMultiplierDerivation_exists degA laur
  have hco' : ∀ (j : ℕ) (k : ℤ) (f : laur.1), laur.presentation.coefficient j k (Ea f) =
      (k : ℂ) * laur.presentation.coefficient j k f := hco
  have hc : ∀ (j : ℕ) (k : ℤ) (f : laur.1), laur.presentation.coefficient j k ((w • Ea) f) =
      (w * k) * laur.presentation.coefficient j k f := fun j k f => by
    rw [LinearMap.smul_apply, map_smul, hco', smul_eq_mul, mul_assoc]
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
  have hz : ∀ (j : ℕ) (k : ℤ), laur.presentation.coefficient j k
      (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
        if k = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
    intro j k
    refine (laur.presentation.coefficient_polynomialMap_of_homogeneous 2
      (LaurentPolynomial.C Polynomial.X) (fun k j hne => ?_) j k).trans (hformC j k)
    rw [hformC j k] at hne
    split_ifs at hne with h
    · obtain ⟨rfl, rfl⟩ := h; norm_num
    · exact absurd rfl hne
  have ha : ∀ (j : ℕ) (k : ℤ), laur.presentation.coefficient j k
      (laur.presentation.polynomialMap (LaurentPolynomial.T 1)) =
        if k = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
    intro j k
    refine (laur.presentation.coefficient_polynomialMap_of_homogeneous degA
      (LaurentPolynomial.T 1) (fun k j hne => ?_) j k).trans (hformT j k)
    rw [hformT j k] at hne
    split_ifs at hne with h
    · obtain ⟨rfl, rfl⟩ := h; norm_num
    · exact absurd rfl hne
  refine ⟨w • Ea, fun f g => ?_, fun n x hx => Submodule.smul_mem _ _ (hgr n x hx), hc, ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hmul, smul_add,
      smul_mul_assoc, mul_smul_comm]
  · apply laur.presentation.eq_zero_of_coefficient
    intro j k
    rw [hc, hz]
    split_ifs with h
    · rw [h.1, Int.cast_zero, mul_zero, zero_mul]
    · rw [mul_zero]
  · apply sub_eq_zero.mp
    apply laur.presentation.eq_zero_of_coefficient
    intro j k
    rw [map_sub, map_smul, hc, ha]
    split_ifs with h
    · rw [h.1, Int.cast_one, mul_one, smul_eq_mul, sub_self]
    · rw [mul_zero, smul_zero, sub_zero]

/-- A derivation of the completion that kills `z` and multiplies `a` by `w` acts on the Laurent
scalars by any derivation `φ` of the scalars with the same two values. -/
theorem coneBulkDerivation_laurentScalar_eq
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) (w : ℂ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (D : degreewiseBulkCoordinateCompletion data.quotData →ₗ[ℂ]
        degreewiseBulkCoordinateCompletion data.quotData)
      (φ : laur.1 →ₗ[ℂ] laur.1),
      (∀ x y, D (x * y) = D x * y + x * D y) →
      D (laurentConeBulkGenerators degA laur C degC wt d data).1 = 0 →
      D (laurentConeBulkGenerators degA laur C degC wt d data).2.1 =
        w • (laurentConeBulkGenerators degA laur C degC wt d data).2.1 →
      (∀ f g : laur.1, φ (f * g) = φ f * g + f * φ g) →
      φ (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)) = 0 →
      φ (laur.presentation.polynomialMap (LaurentPolynomial.T 1)) =
        w • laur.presentation.polynomialMap (LaurentPolynomial.T 1) →
      ∀ s : laur.1, D (degreewiseCompletionCanonicalMap data.quotData
        (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) :
          Raw[ℂ, laur.1, C, d]))) =
        degreewiseCompletionCanonicalMap data.quotData
          (((φ s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) :
            Raw[ℂ, laur.1, C, d])) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro D φ hmul hz ha hφmul hφz hφa s
  let : Ring BulkPoly[ℂ, d] := Algebra.TensorProduct.instRing
  let : Algebra ℂ BulkPoly[ℂ, d] := Algebra.TensorProduct.instAlgebra
  let : Ring (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instRing
  let : Algebra ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instAlgebra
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
  change D (can (t s)) = can (t (φ s))
  refine sub_eq_zero.mp (coneBulkCoefficient_separation data _ (fun c mb => ?_))
  let ψ : laur.1 →ₗ[ℂ] laur.1 := coneBulkCoefficient data c mb ∘ₗ
    (D ∘ₗ can.toLinearMap ∘ₗ t - can.toLinearMap ∘ₗ t ∘ₗ φ)
  have hψ : ∀ u, ψ u = coneBulkCoefficient data c mb (D (can (t u)) - can (t (φ u))) :=
    fun _ => rfl
  have hR : ∀ (v : laur.1) (x : degreewiseBulkCoordinateCompletion data.quotData),
      coneBulkCoefficient data c mb (x * can (t v)) = coneBulkCoefficient data c mb x * v :=
    fun v x => (coneBulkCoefficient_scalar_both data c mb v x).2
  have hL : ∀ (u : laur.1) (x : degreewiseBulkCoordinateCompletion data.quotData),
      coneBulkCoefficient data c mb (can (t u) * x) = u * coneBulkCoefficient data c mb x :=
    fun u x => (coneBulkCoefficient_scalar_both data c mb u x).1
  have hleib : ∀ u v : laur.1, ψ (u * v) = ψ u * v + u * ψ v := by
    intro u v
    have h : D (can (t (u * v))) - can (t (φ (u * v))) =
        (D (can (t u)) - can (t (φ u))) * can (t v) +
          can (t u) * (D (can (t v)) - can (t (φ v))) := by
      rw [htmul, hmul, hφmul, map_add, map_add, htmul, htmul, sub_mul, mul_sub]
      abel
    rw [hψ, h, map_add, hR, hL, ← hψ, ← hψ]
  obtain ⟨hzg, hag⟩ := laurentConeBulkGenerators_z_a degA laur C degC wt d data
  rw [hzg] at hz
  rw [hag] at ha
  have hψz : ψ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.C Polynomial.X)) = 0 := by
    have h : D (can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.C Polynomial.X)))) = 0 := hz
    have h' : φ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.C Polynomial.X)) = 0 := hφz
    rw [hψ, h, h', map_zero, map_zero, sub_zero, map_zero]
  have hψa : ψ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.T 1)) = 0 := by
    have h : D (can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.T 1)))) =
      w • can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.T 1))) := ha
    have h' : φ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.T 1)) =
      w • LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
        (LaurentPolynomial.T 1) := hφa
    rw [hψ, h, h', map_smul, map_smul, sub_self, map_zero]
  exact laurentDerivation_eq_zero_of_kills_z_a degA hdegA laur ψ hleib hψz hψa s

/-- On a presented Laurent cone-and-bulk completion, a continuous derivation that kills `z` and the
bulk coordinates, multiplies `a` by `w` and acts on the curve coordinates by `χ` multiplies the
coefficient of `z ^ j a ^ k` in every `(c, mb)` coefficient by `w k + χ c`. -/
theorem coneBulkCoefficient_of_weightedDerivation
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) (w : ℂ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (χ : C →+ ℂ) (D : A →ₗ[ℂ] A), @Continuous A A τ τ D →
      (∀ x y, D (x * y) = D x * y + x * D y) → D z = 0 → D a = w • a →
      (∀ c, D (Q c) = χ c • Q c) → (∀ k, D (b k) = 0) →
      ∀ (h : A = coneBulkCompletedAlgebra data) (c : C)
        (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (x : A) (j : ℕ) (k : ℤ),
        laur.presentation.coefficient j k
            (coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv (D x))) =
          (w * k + χ c) * laur.presentation.coefficient j k
            (coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc χ D hD hmul hz ha hQ hb h c mb x j k
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  have he : ∀ y, (eqToIso h).toAlgEquiv y = y := fun _ => rfl
  rw [he, he]
  obtain ⟨φ, hφmul, hφgr, hφco, hφz, hφa⟩ := exists_weightedLaurentDerivation degA laur w
  have hs := coneBulkDerivation_laurentScalar_eq degA hdegA laur C degC wt d data w D φ
    hmul hz ha hφmul hφz hφa
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  exact coneBulk_derivation_coefficient data
    (AlgEquiv.refl (R := ℂ) (A₁ := degreewiseBulkCoordinateCompletion data.quotData))
    continuous_id continuous_id D hD hmul φ hφgr χ
    (fun f => degreewiseCompletionCanonicalMap data.quotData ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1))
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2
    (fun _ => rfl) (fun c => laurentConeBulkGenerators_curve degA laur C degC wt d data c)
    (fun k => laurentConeBulkGenerators_bulk degA laur C degC wt d data k)
    hs hQ hb laur.presentation.coefficient (fun _ k => w * k) hφco x c mb j k

end HodgeAtoms
