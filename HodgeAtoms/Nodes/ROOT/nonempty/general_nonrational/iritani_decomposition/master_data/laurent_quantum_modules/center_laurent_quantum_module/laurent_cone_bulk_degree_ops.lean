module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_scalar_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_scalar_multiplier_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.cone_bulk_completion_scalar_leibniz_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.cone_bulk_completion_scalar_alg_hom_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_degree_coordinates_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_character_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense.continuous_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

private theorem laurentEulerGeneratorValues (degA : ℤ) : ∀ {K0 : Type} [CommRing K0] [Algebra ℂ K0]
    {G : ℤ → Submodule ℂ K0} (p : LaurentCompletionPresentation ℂ 2 degA K0 G)
    (Ez Ea : K0 →ₗ[ℂ] K0),
    (∀ (j : ℕ) (k : ℤ) (f : K0), p.coefficient j k (Ez f) = (j : ℂ) * p.coefficient j k f) →
    (∀ (j : ℕ) (k : ℤ) (f : K0), p.coefficient j k (Ea f) = (k : ℂ) * p.coefficient j k f) →
    Ez (p.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
      p.polynomialMap (LaurentPolynomial.C Polynomial.X) ∧
    Ea (p.polynomialMap (LaurentPolynomial.C Polynomial.X)) = 0 ∧
    Ez (p.polynomialMap (LaurentPolynomial.T 1)) = 0 ∧
    Ea (p.polynomialMap (LaurentPolynomial.T 1)) =
      p.polynomialMap (LaurentPolynomial.T 1) := by
  intro K0 _ _ G p Ez Ea hEzc hEac
  have hformCz : ∀ (j : ℕ) (k : ℤ),
      (((LaurentPolynomial.C Polynomial.X).coeff k).coeff j) =
        if k = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
    intro j k
    by_cases hj : j = 1 <;> by_cases hk : k = 0 <;>
      simp [hj, hk, Polynomial.coeff_X, eq_comm]
  have hformTa : ∀ (j : ℕ) (k : ℤ),
      ((((LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))).coeff k).coeff j) =
        if k = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
    intro j k
    by_cases hj : j = 0 <;> by_cases hk : k = 1 <;>
      simp [hj, hk, Polynomial.coeff_one, eq_comm]
  have hfCz : ∀ (k : ℤ) (j : ℕ),
      (((LaurentPolynomial.C (Polynomial.X : Polynomial ℂ)).coeff k).coeff j) ≠ 0 →
        (j : ℤ) * 2 + k * degA = 2 := by
    intro k j hne
    rw [hformCz j k] at hne
    split_ifs at hne with h
    · obtain ⟨rfl, rfl⟩ := h; norm_num
    · exact absurd rfl hne
  have hfTa : ∀ (k : ℤ) (j : ℕ),
      ((((LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℂ))).coeff k).coeff j) ≠ 0 →
        (j : ℤ) * 2 + k * degA = degA := by
    intro k j hne
    rw [hformTa j k] at hne
    split_ifs at hne with h
    · obtain ⟨rfl, rfl⟩ := h; norm_num
    · exact absurd rfl hne
  have hzcoeff : ∀ (j : ℕ) (k : ℤ),
      p.coefficient j k (p.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
        if k = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
    intro j k
    exact (p.coefficient_polynomialMap_of_homogeneous 2
      (LaurentPolynomial.C Polynomial.X) hfCz j k).trans (hformCz j k)
  have hacoeff : ∀ (j : ℕ) (k : ℤ),
      p.coefficient j k (p.polynomialMap (LaurentPolynomial.T 1)) =
        if k = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
    intro j k
    exact (p.coefficient_polynomialMap_of_homogeneous degA
      (LaurentPolynomial.T 1) hfTa j k).trans (hformTa j k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply p.eq_zero_of_coefficient
    intro j k
    rw [map_sub, hEzc, hzcoeff]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; norm_num
    · simp
  · apply p.eq_zero_of_coefficient
    intro j k
    rw [hEac, hzcoeff]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp
  · apply p.eq_zero_of_coefficient
    intro j k
    rw [hEzc, hacoeff]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp
  · apply sub_eq_zero.mp
    apply p.eq_zero_of_coefficient
    intro j k
    rw [map_sub, hEac, hacoeff]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; norm_num
    · simp

/-- Add the weighted scalar Euler lift to each character derivation. -/
private theorem weightedCurveDerivations
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {U : AlgCat.{0} ℂ} [TopologicalSpace U] [ContinuousAdd U] [ContinuousConstSMul ℂ U]
    (g : U × U × (C → U) × ({k : ℕ // 0 < k} → U)) (s : S → U)
    (coeff : ℕ → ℤ → S →ₗ[ℂ] ℂ) (Ea : S →ₗ[ℂ] S)
    (hc : ∀ j k f, coeff j k (Ea f) = (k : ℂ) * coeff j k f)
    (A : U →ₗ[ℂ] U) (hA : Continuous A)
    (hmul : ∀ x y, A (x * y) = A x * y + x * A y)
    (hz : A g.1 = 0) (ha : A g.2.1 = g.2.1)
    (hQ : ∀ c, A (g.2.2.1 c) = 0) (hb : ∀ k, A (g.2.2.2 k) = 0)
    (hs : ∀ f, A (s f) = s (Ea f)) (hw : ∀ (w : ℂ) f, s (w • f) = w • s f)
    (hχ : ∀ χ : C →+ ℂ, ∃ D : U →ₗ[ℂ] U,
      Continuous D ∧ (∀ x y, D (x * y) = D x * y + x * D y) ∧
      D g.1 = 0 ∧ D g.2.1 = 0 ∧ (∀ c, D (g.2.2.1 c) = χ c • g.2.2.1 c) ∧
      (∀ k, D (g.2.2.2 k) = 0) ∧ (∀ f, D (s f) = 0)) :
    ∃ L : (C →+ ℂ) → ℂ → U →ₗ[ℂ] U,
      (∀ χ w, Continuous (L χ w)) ∧
      (∀ χ w x y, L χ w (x * y) = L χ w x * y + x * L χ w y) ∧
      (∀ χ w, L χ w g.1 = 0) ∧ (∀ χ w, L χ w g.2.1 = w • g.2.1) ∧
      (∀ χ w c, L χ w (g.2.2.1 c) = χ c • g.2.2.1 c) ∧
      (∀ χ w k, L χ w (g.2.2.2 k) = 0) ∧
      (∀ χ w f, ∃ f', (∀ j k, coeff j k f' = ((k : ℂ) * w) * coeff j k f) ∧
        L χ w (s f) = s f') := by
  choose D hD hprod hDz hDa hDQ hDb hDs using hχ
  refine ⟨fun χ w => D χ + w • A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun χ w => (hD χ).add (hA.const_smul w)
  · intro χ w x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hprod, hmul, smul_add,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    abel
  · intro χ w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hDz, hz, smul_zero, add_zero]
  · intro χ w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hDa, ha, zero_add]
  · intro χ w c
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hDQ, hQ, smul_zero, add_zero]
  · intro χ w k
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hDb, hb, smul_zero, add_zero]
  · intro χ w f
    refine ⟨w • Ea f, ?_, ?_⟩
    · intro j k
      rw [map_smul, hc, smul_eq_mul, ← mul_assoc, mul_comm w]
    · rw [LinearMap.add_apply, LinearMap.smul_apply, hDs, hs, zero_add, hw]

/-- Evaluate the three lifted maps and the character derivations using only the
canonical map and the presentation of the coordinates in the target algebra. -/
private theorem useLaurentDegreeLifts
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {d : {a : ℕ // 0 < a} → ℕ}
    {U : AlgCat.{0} ℂ} [TopologicalSpace U]
    (ι : TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d) →ₐ[ℂ] U)
    (z0 a0 : S) (g : U × U × (C → U) × ({k : ℕ // 0 < k} → U)) (s : S → U)
    (hp : (g, s) =
      ((ι ((z0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1),
        ι ((a0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1),
        fun c => ι (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1),
        fun k => ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)),
       fun f => ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)))
    (coeff : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (R : S →ₐ[ℂ] S) (Ez Ea : S →ₗ[ℂ] S)
    (hr : ∀ j k f, coeff j k (R f) = (-1 : ℂ) ^ j * coeff j k f)
    (hrz : R z0 = -z0) (hra : R a0 = a0)
    (hzm : ∀ x y, Ez (x * y) = Ez x * y + x * Ez y)
    (ham : ∀ x y, Ea (x * y) = Ea x * y + x * Ea y)
    (hzc : ∀ j k f, coeff j k (Ez f) = (j : ℂ) * coeff j k f)
    (hac : ∀ j k f, coeff j k (Ea f) = (k : ℂ) * coeff j k f)
    (hv : Ez z0 = z0 ∧ Ea z0 = 0 ∧ Ez a0 = 0 ∧ Ea a0 = a0)
    (ht : ContinuousAdd U ∧ ContinuousConstSMul ℂ U)
    (hR : ∃ F : U →ₐ[ℂ] U, Continuous F ∧ ∀ x,
      F (ι x) = ι (TensorProduct.map (TensorProduct.map R.toLinearMap LinearMap.id) LinearMap.id x))
    (hZ : ∃ Z : U →ₗ[ℂ] U, Continuous Z ∧ (∀ x y, Z (x * y) = Z x * y + x * Z y) ∧
      ∀ x, Z (ι x) = ι (TensorProduct.map (TensorProduct.map Ez LinearMap.id) LinearMap.id x))
    (hA : ∃ A : U →ₗ[ℂ] U, Continuous A ∧ (∀ x y, A (x * y) = A x * y + x * A y) ∧
      ∀ x, A (ι x) = ι (TensorProduct.map (TensorProduct.map Ea LinearMap.id) LinearMap.id x))
    (hχ : ∀ χ : C →+ ℂ,
      let scalar (f : S) := ι ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)
      let Q (c : C) := ι (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1)
      let b (k : {a : ℕ // 0 < a}) := ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)
      ∀ (T : AlgCat ℂ) (e : T = U),
        let lift : U → T := (congrArg (fun B : AlgCat ℂ => (B : Type)) e).symm.mp
        letI : TopologicalSpace T :=
          (congrArg (fun B : AlgCat ℂ => TopologicalSpace B) e).symm.mp ‹TopologicalSpace U›
        ∃ D : T →ₗ[ℂ] T, Continuous D ∧ D 1 = 0 ∧
          (∀ x y, D (x * y) = D x * y + x * D y) ∧
          (∀ f, D (lift (scalar f)) = 0) ∧
          (∀ c, D (lift (Q c)) = χ c • lift (Q c)) ∧
          (∀ k, D (lift (b k)) = 0)) :
    ∃ (F : U →ₐ[ℂ] U) (Z : U →ₗ[ℂ] U) (L : (C →+ ℂ) → ℂ → U →ₗ[ℂ] U),
      Continuous F ∧ F g.1 = -g.1 ∧ F g.2.1 = g.2.1 ∧
      (∀ c, F (g.2.2.1 c) = g.2.2.1 c) ∧ (∀ k, F (g.2.2.2 k) = g.2.2.2 k) ∧
      (∀ f, ∃ f', (∀ j k, coeff j k f' = (-1 : ℂ) ^ j * coeff j k f) ∧ F (s f) = s f') ∧
      Continuous Z ∧ (∀ x y, Z (x * y) = Z x * y + x * Z y) ∧
      Z g.1 = g.1 ∧ Z g.2.1 = 0 ∧ (∀ c, Z (g.2.2.1 c) = 0) ∧ (∀ k, Z (g.2.2.2 k) = 0) ∧
      (∀ f, ∃ f', (∀ j k, coeff j k f' = (j : ℂ) * coeff j k f) ∧ Z (s f) = s f') ∧
      (∀ χ w, Continuous (L χ w)) ∧
      (∀ χ w x y, L χ w (x * y) = L χ w x * y + x * L χ w y) ∧
      (∀ χ w, L χ w g.1 = 0) ∧ (∀ χ w, L χ w g.2.1 = w • g.2.1) ∧
      (∀ χ w c, L χ w (g.2.2.1 c) = χ c • g.2.2.1 c) ∧
      (∀ χ w k, L χ w (g.2.2.2 k) = 0) ∧
      (∀ χ w f, ∃ f', (∀ j k, coeff j k f' = ((k : ℂ) * w) * coeff j k f) ∧
        L χ w (s f) = s f') := by
  have hOne (δ : S →ₗ[ℂ] S) (hm : ∀ x y, δ (x * y) = δ x * y + x * δ y) :
      δ 1 = (0 : ℂ) • (1 : S) := by
    have h := hm 1 1
    rw [mul_one, mul_one, one_mul] at h
    rw [zero_smul]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  obtain ⟨F, hFc, hFe⟩ := hR
  obtain ⟨Z, hZc, hZm, hZe⟩ := hZ
  obtain ⟨A, hAc, hAm, hAe⟩ := hA
  obtain ⟨hFs, hz, ha, hzero, hneg, hw, hFQ, hFb⟩ :=
    laurentConeBulkDegreeCoordinatesAbstract ι.toLinearMap R.toLinearMap 1
      (by simp) F.toLinearMap hFe z0 a0 g s hp
  obtain ⟨hZs, _, _, _, _, _, hZQ, hZb⟩ :=
    laurentConeBulkDegreeCoordinatesAbstract ι.toLinearMap Ez 0 (hOne Ez hzm) Z hZe z0 a0 g s hp
  obtain ⟨hAs, _, _, _, _, _, hAQ, hAb⟩ :=
    laurentConeBulkDegreeCoordinatesAbstract ι.toLinearMap Ea 0 (hOne Ea ham) A hAe z0 a0 g s hp
  have hF : ∀ f, F (s f) = s (R f) := hFs
  have hgz : g.1 = s z0 := hz
  have hga : g.2.1 = s a0 := ha
  have hAz : A g.1 = 0 := by rw [hgz, hAs, hv.2.1, hzero]
  have hAa : A g.2.1 = g.2.1 := by rw [hga, hAs, hv.2.2.2]
  have := ht.1
  have := ht.2
  have hcurve := weightedCurveDerivations g s coeff Ea hac A hAc hAm hAz hAa
    (fun c => (hAQ c).trans (zero_smul ℂ _)) (fun k => (hAb k).trans (zero_smul ℂ _))
    hAs hw (by
      intro χ
      obtain ⟨D, hDc, _, hDm, hDs, hDQ, hDb⟩ := hχ χ U rfl
      refine ⟨D, hDc, hDm, ?_⟩
      have hg := congrArg Prod.fst hp
      have hs := congrArg Prod.snd hp
      dsimp only at hg hs
      rw [hg, hs]
      exact ⟨hDs z0, hDs a0, hDQ, hDb, hDs⟩)
  obtain ⟨L, hL⟩ := hcurve
  refine ⟨F, Z, L, hFc, ?_, ?_, ?_, ?_, ?_, hZc, hZm, ?_, ?_, ?_, ?_, ?_, hL⟩
  · rw [hgz, hF, hrz]
    exact hneg z0
  · rw [hga, hF, hra]
  · exact fun c => (hFQ c).trans (one_smul ℂ _)
  · exact fun k => (hFb k).trans (one_smul ℂ _)
  · exact fun f => ⟨R f, fun j k => hr j k f, hF f⟩
  · rw [hgz, hZs, hv.1]
  · rw [hga, hZs, hv.2.2.1, hzero]
  · exact fun c => (hZQ c).trans (zero_smul ℂ _)
  · exact fun k => (hZb k).trans (zero_smul ℂ _)
  · exact fun f => ⟨Ez f, fun j k => hzc j k f, hZs f⟩

set_option cleanup.letToHave false in
/-- The degree-preserving Laurent coefficient operators on the canonical degreewise completion:
reflection `z ↦ -z`, the `z`-Euler derivation, and the curve Euler derivations `D_{χ,w}`, each
continuous for `degreewiseCompletionTopology`, with the stated action on every Laurent scalar
through its coefficients of `z^j a^k`. -/
@[blueprint "laurent_cone_bulk_degree_ops"]
theorem laurentConeBulkDegreeOps_exists
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance
      laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
      laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 C inferInstance degC wt hwt d) :
    ∃ (reflect : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₐ[ℂ]
          (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ))
      (zEuler : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₗ[ℂ]
          (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ))
      (curveDerivation : (C →+ ℂ) → ℂ →
          (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₗ[ℂ]
          (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ)),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) reflect ∧
      reflect (laurentConeBulkGenerators degA laur C degC wt d data).1 =
        -(laurentConeBulkGenerators degA laur C degC wt d data).1 ∧
      reflect (laurentConeBulkGenerators degA laur C degC wt d data).2.1 =
        (laurentConeBulkGenerators degA laur C degC wt d data).2.1 ∧
      (∀ c : C, reflect ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) =
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) ∧
      (∀ k : {k : ℕ // 0 < k},
        reflect ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) =
          (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) ∧
      (∀ f : laur.1, ∃ f' : laur.1,
        (∀ j k, laur.2.2.2.2.1.2.2 j k f' =
          (-1 : ℂ) ^ j * laur.2.2.2.2.1.2.2 j k f) ∧
        reflect (laurentConeBulkScalar degA laur C degC wt d data f) =
          laurentConeBulkScalar degA laur C degC wt d data f') ∧
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) zEuler ∧
      (∀ f g, zEuler (f * g) = zEuler f * g + f * zEuler g) ∧
      zEuler (laurentConeBulkGenerators degA laur C degC wt d data).1 =
        (laurentConeBulkGenerators degA laur C degC wt d data).1 ∧
      zEuler (laurentConeBulkGenerators degA laur C degC wt d data).2.1 = 0 ∧
      (∀ c : C, zEuler ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) = 0) ∧
      (∀ k : {k : ℕ // 0 < k},
        zEuler ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) = 0) ∧
      (∀ f : laur.1, ∃ f' : laur.1,
        (∀ j k, laur.2.2.2.2.1.2.2 j k f' =
          (j : ℂ) * laur.2.2.2.2.1.2.2 j k f) ∧
        zEuler (laurentConeBulkScalar degA laur C degC wt d data f) =
          laurentConeBulkScalar degA laur C degC wt d data f') ∧
      (∀ χ w, @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) (curveDerivation χ w)) ∧
      (∀ χ w f g, curveDerivation χ w (f * g) =
        curveDerivation χ w f * g + f * curveDerivation χ w g) ∧
      (∀ χ w, curveDerivation χ w (laurentConeBulkGenerators degA laur C degC wt d data).1 = 0) ∧
      (∀ χ w, curveDerivation χ w (laurentConeBulkGenerators degA laur C degC wt d data).2.1 =
        w • (laurentConeBulkGenerators degA laur C degC wt d data).2.1) ∧
      (∀ χ w c, curveDerivation χ w
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) =
        χ c • (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) ∧
      (∀ χ w k, curveDerivation χ w
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) = 0) ∧
      (∀ χ w (f : laur.1), ∃ f' : laur.1,
        (∀ j k, laur.2.2.2.2.1.2.2 j k f' =
          ((k : ℂ) * w) * laur.2.2.2.2.1.2.2 j k f) ∧
        curveDerivation χ w (laurentConeBulkScalar degA laur C degC wt d data f) =
          laurentConeBulkScalar degA laur C degC wt d data f') := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  let : Ring (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instRing
  let : Algebra ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instAlgebra
  let : Ring (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instRing
  let : Algebra ℂ (TensorProduct ℂ (TensorProduct ℂ laur.1 (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instAlgebra
  refine (laurentScalarReflection_exists degA laur).elim ?_
  intro R hr
  refine (laurentScalarMultiplierDerivation_exists degA laur).elim ?_
  intro Ez hE
  refine hE.elim ?_
  intro Ea he
  have hc := he.2.2.2.2
  have hv := laurentEulerGeneratorValues degA laur.presentation Ez Ea hc.1 hc.2
  have hR := coneBulkCompletionScalarAlgHomLift_exists data R hr.1
  have hZ := coneBulkCompletionScalarLeibnizLift_exists data Ez he.2.2.1 he.1
  have hA := coneBulkCompletionScalarLeibnizLift_exists data Ea he.2.2.2.1 he.2.1
  let : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  have ht := degreewiseCompletionContinuousOperations data.quotData
    (T := degreewiseBulkCoordinateCompletion data.quotData) rfl HEq.rfl
  have hχ := fun χ : C →+ ℂ =>
    coneBulkCharacterDerivation ℂ laur.1 laur.2.2.2.1 laur.2.2.2.2.2.1
      laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 C degC wt hwt d χ data hdata
      data.quotData rfl
  have hp := laurentConeBulkGenerators_scalar_pair degA laur C degC wt d data
  have transfer := by
    with_reducible_and_instances
      exact @useLaurentDegreeLifts laur.1 laur.2.1 laur.2.2.1 C inferInstance d
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ)
        (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionCanonicalMap data.quotData)
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X))
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1))
        (laurentConeBulkGenerators degA laur C degC wt d data)
        (laurentConeBulkScalar degA laur C degC wt d data) hp
  with_reducible_and_instances
    exact transfer laur.2.2.2.2.1.2.2 R Ez Ea hr.2.1 hr.2.2.1 hr.2.2.2
      he.1 he.2.1 hc.1 hc.2 hv ht hR hZ hA hχ

end HodgeAtoms
