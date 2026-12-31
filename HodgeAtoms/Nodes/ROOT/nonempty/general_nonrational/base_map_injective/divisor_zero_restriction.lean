module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The linear substitution by the diagonal matrix with entry `1` on `S` and `0` off `S` sends the
variables with label outside `S` to `0` and fixes every other variable. -/
private theorem bulkLinearSubstitution_diagonal_indicator {T : Type} [AddCommMonoid T] [Module ℂ T]
    {L : ℕ} (b : {k : ℕ // 0 < k} → T) (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (hj : Function.Injective j) (S : Finset (Fin (L + 1)))
    [∀ k, Decidable (∃ α ∉ S, j α = k)] :
    bulkLinearSubstitution b j
        (Matrix.diagonal (fun α : Fin (L + 1) => if α ∈ S then (1 : ℂ) else 0)) =
      (fun k => if ∃ α ∉ S, j α = k then 0 else b k) := by
  funext k
  unfold bulkLinearSubstitution
  by_cases hk : ∃ β, j β = k
  · obtain ⟨β, rfl⟩ := hk
    rw [ite_eq_left ⟨β, rfl⟩, Finset.sum_eq_single β
      (fun β' _ hne => ite_eq_right fun h => hne (hj h)) (by simp), ite_eq_left rfl,
      Finset.sum_eq_single β
        (fun α _ hne => by rw [Matrix.diagonal_apply_ne _ hne.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    by_cases hβ : β ∈ S
    · rw [ite_eq_left hβ, one_smul, ite_eq_right]
      rintro ⟨α, hα, heq⟩
      exact hα (hj heq ▸ hβ)
    · rw [ite_eq_right hβ, zero_smul, ite_eq_left ⟨β, hβ, rfl⟩]
  · rw [ite_eq_right hk, ite_eq_right]
    rintro ⟨α, -, heq⟩
    exact hk ⟨α, heq⟩

set_option cleanup.letToHave false in
/-- Let `A` be identified with a completed Laurent cone-and-bulk algebra with positive curve
weights, and let `σ₀` be the bulk-free substitution sending the bulk variables with label outside
`S` to `0` and fixing the others. If `x` has degree `w` and its coefficients lie in a given
submodule, then the restriction of `σ₀ x` to `Q = b = 0` has degree `w`. -/
theorem coneBulkZeroRestriction_bulkFreeSubstitution_mem_degree
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt : ∀ q : C, q ≠ 0 → 0 < wt q)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A}
    {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ _ _ d z a Q b)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (S : Finset (Fin (L + 1))) [∀ k, Decidable (∃ α ∉ S, j α = k)]
    (σ₀ : A →ₐ[ℂ] A)
    (hσ₀ : @IsBulkFreeSubstitution A _ _ τ _ _ d z a Q b ops σ₀
      (fun k => if ∃ α ∉ S, j α = k then 0 else b k))
    (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
    (hstruct : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      IsActualConeBulkStructure data (eqToIso hA).toAlgEquiv grading 𝒜 F)
    (S₀ : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      Submodule ℂ laur.1)
    (w : ℤ) (x : A)
    (hx : x ∈ ⨆ p : ZMod 2, grading (w, p))
    (hS₀ : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      IsConeBulkCoefficientLimit data (eqToIso hA).toAlgEquiv S₀ x) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkZeroRestriction data ((eqToIso hA).toAlgEquiv (σ₀ x)) ∈ laur.2.2.2.1 w := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  let : TopologicalSpace A := τ
  rw [← bulkLinearSubstitution_diagonal_indicator b j hj S] at hσ₀
  have hinv := coneBulkZeroRestrictionOfEq_linearSubstitution degA laur C degC wt hwt d data hA
    hcoords ops j _ hj σ₀ hσ₀.1.1 hσ₀.2 hσ₀.1.2.2.2.2 x
  rw [coneBulkZeroRestrictionOfEq_def, coneBulkZeroRestrictionOfEq_def] at hinv
  rw [hinv]
  exact (coneBulkZeroRestriction_mem_of_degree data (eqToIso hA).toAlgEquiv grading 𝒜 F
    hstruct S₀ w x hx hS₀).1

end HodgeAtoms
