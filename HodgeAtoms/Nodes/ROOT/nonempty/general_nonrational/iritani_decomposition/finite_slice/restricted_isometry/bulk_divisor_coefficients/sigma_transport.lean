module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.parity_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

public section

open scoped TensorProduct
namespace HodgeAtoms.BlowupCoefficientRings

/-- Intertwining parity and respecting truncations in the completions supply
both conditions on the underlying filtered coefficient map. -/
theorem filtered_parity_of_truncations
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {f g : M →+ ℤ} {w v : M →+ ℝ}
    {d t : {a : ℕ // 0 < a} → ℕ}
    (D : ConeBulkCompletionData ℂ S GS M f w d)
    (E : ConeBulkCompletionData ℂ S GS M g v t)
    {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra D) (e' : B ≃ₐ[ℂ] coneBulkCompletedAlgebra E)
    {gr : ℤ × ZMod 2 → Submodule ℂ A} {gr' : ℤ × ZMod 2 → Submodule ℂ B}
    {U : ZMod 2 → Submodule ℂ A} {V : ZMod 2 → Submodule ℂ B} [GradedAlgebra V]
    {F : ℕ → Ideal A} {G : ℕ → Ideal B}
    (hA : IsActualConeBulkStructure D e gr U F) (hB : IsActualConeBulkStructure E e' gr' V G)
    (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E)
    (hσ : ∀ n, ∃ m, ∀ x, ConeBulkTruncationZero D m x → ConeBulkTruncationZero E n (σ x))
    (π : A →ₗ[ℂ] A) (π' : B →ₗ[ℂ] B)
    (hπ : ∀ p x, x ∈ U p → π x = (-1 : ℤ) ^ p.val • x)
    (hπ' : ∀ p x, x ∈ V p → π' x = (-1 : ℤ) ^ p.val • x)
    (φ : A →ₐ[ℂ] B) (he : ∀ x, e' (φ x) = σ (e x))
    (hpar : ∀ x, π' (φ x) = φ (π x)) :
    (∀ n, ∃ m, ∀ x ∈ F m, φ x ∈ G n) ∧
    (∀ p x, x ∈ U p → φ x ∈ V p) := by
  constructor
  · intro n
    obtain ⟨m, hm⟩ := hσ n
    refine ⟨m, fun x hx => ?_⟩
    have h := (isActualConeBulkStructure_filtration_iff D e gr U F hA m x).mp hx
    have ht := hm (e x) (coneBulkTruncationZero_of_components D m (e x) h)
    rw [← he] at ht
    exact (isActualConeBulkStructure_filtration_iff E e' gr' V G hB n (φ x)).mpr
      (coneBulkTruncationZero_component E n (e' (φ x)) ht)
  · intro p x hx
    apply mem_of_parity_apply V π' hπ' p
    rw [hpar, hπ p x hx, map_zsmul]

/-- A substitution matching Laurent scalars and curve generators matches
every pure curve term with arbitrary Laurent coefficient across bulk degrees. -/
theorem sigma_laurent_curve_term
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M]
    {f g : M →+ ℤ} {w v : M →+ ℝ} {d t : {a : ℕ // 0 < a} → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ g v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E),
    (∀ x, σ (laurentConeBulkScalar du laur M f w d D x) =
      laurentConeBulkScalar du laur M g v t E x) →
    (∀ k, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
      (laurentConeBulkGenerators du laur M g v t E).2.2.1 k) →
    ∀ (x : laur.1) (k : M),
      σ (degreewiseCompletionCanonicalMap D.quotData
        ((x ⊗ₜ[ℂ] AddMonoidAlgebra.single k (1 : ℂ)) ⊗ₜ[ℂ] 1)) =
      degreewiseCompletionCanonicalMap E.quotData
        ((x ⊗ₜ[ℂ] AddMonoidAlgebra.single k (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro σ hs hq x k
  have h := (map_mul σ (laurentConeBulkScalar du laur M f w d D x)
    ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k)).trans
    (congrArg₂ (· * ·) (hs x) (hq k))
  simp only [laurentConeBulkScalar_apply, laurentConeBulkGenerators_curve,
    ← map_mul (degreewiseCompletionCanonicalMap D.quotData),
    ← map_mul (degreewiseCompletionCanonicalMap E.quotData),
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  exact h

end HodgeAtoms.BlowupCoefficientRings
