module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.graded_basis_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.zfree_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.bulk_nilpotent
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.DirectSum.Module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.bulk_coordinate_limit

public section

namespace HodgeAtoms
open BlowupCoefficientRings
open scoped TensorProduct Classical DirectSum

/-- Reexpress a homogeneous bulk tensor in an arbitrary homogeneous basis.
All coefficients have the required degrees, satisfy the prescribed coefficient
limit, and tend to zero under powers in each filtration quotient. -/
theorem bulkLinear_basis_conditions
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] {K : Type} [Fintype K]
    {V : ℕ → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    {L : ℕ} (phi : Module.Basis (Fin (L + 1)) ℂ (⨁ q, V q))
    (deg : Fin (L + 1) → ℕ) (hphi : ∀ l q, q ≠ deg l → (phi l) q = 0)
    (bs : K → ⨁ q, V q) (δ : K → ℕ)
    (hbs : ∀ i q, q ≠ δ i → (bs i) q = 0) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β | wt β < B}.Finite) →
      ∀ b : {a : ℕ // 0 < a} → A,
      (∀ k, e (b k) = degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) →
      ∀ S₀ : Submodule ℂ laur.carrier, (∀ k, IsConeBulkCoefficientLimit data e S₀ (b k)) →
      ∀ j : K → {a : ℕ // 0 < a}, (∀ i, d (j i) = δ i) →
      ∃ u : Fin (L + 1) → A,
        (∑ l, phi l ⊗ₜ[ℂ] u l) = ∑ i, bs i ⊗ₜ[ℂ] b (j i) ∧
        (∀ l, u l ∈ grading (2 - (deg l : ℤ), ((deg l : ℤ) : ZMod 2))) ∧
        (∀ l, IsConeBulkCoefficientLimit data e S₀ (u l)) ∧
        (∀ l m, ∃ N : ℕ, ∀ n ≥ N, u l ^ n ∈ F m) := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 F hG hpos hfin b hb S₀ hz j hj
  let t := fun i => b (j i)
  have ht : ∀ i, t i ∈ grading (2 - (δ i : ℤ), ((δ i : ℤ) : ZMod 2)) := by
    intro i
    rw [← hj i, Int.cast_natCast]
    exact canonicalBulk_mem_grading data e grading 𝒜 F hG (j i) (t i) (hb (j i))
  obtain ⟨hg, hsum⟩ := graded_basis_change phi deg hphi bs δ hbs grading t ht
  refine ⟨(fun l => ∑ i, phi.repr (bs i) l • t i), hsum, hg, ?_, ?_⟩
  · exact fun l => isConeBulkCoefficientLimit_sum data e S₀ Finset.univ
      (fun i => phi.repr (bs i) l) t (fun i _ => hz (j i))
  · exact fun l => pow_tendsto_bulkLinear laur data e grading 𝒜 F hG hpos hfin b hb j
      (fun i => phi.repr (bs i) l)

/-- `bulkLinear_basis_conditions` for the bulk coordinates `b` of a presentation of the
completed algebra: the canonical values and the coefficient limits of the `b k` are supplied by
the presentation. -/
theorem bulkLinear_basis_conditions_of_coordinates
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 M inferInstance degM wt d)
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt d data)
    {K : Type} [Fintype K]
    {V : ℕ → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    {L : ℕ} (phi : Module.Basis (Fin (L + 1)) ℂ (⨁ q, V q))
    (deg : Fin (L + 1) → ℕ) (hphi : ∀ l q, q ≠ deg l → (phi l) q = 0)
    (bs : K → ⨁ q, V q) (δ : K → ℕ)
    (hbs : ∀ i q, q ≠ δ i → (bs i) q = 0) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data (CategoryTheory.eqToIso hA).toAlgEquiv grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β | wt β < B}.Finite) →
      ∀ (τ : TopologicalSpace A) (z a : A) (Q : M → A) (b : {a : ℕ // 0 < a} → A),
      LaurentConeBulkCoordinatesOn du laur M degM wt d data A τ z a Q b →
      ∀ S₀ : Submodule ℂ laur.carrier, (1 : laur.carrier) ∈ S₀ →
      ∀ j : K → {a : ℕ // 0 < a}, (∀ i, d (j i) = δ i) →
      ∃ u : Fin (L + 1) → A,
        (∑ l, phi l ⊗ₜ[ℂ] u l) = ∑ i, bs i ⊗ₜ[ℂ] b (j i) ∧
        (∀ l, u l ∈ grading (2 - (deg l : ℤ), ((deg l : ℤ) : ZMod 2))) ∧
        (∀ l, IsConeBulkCoefficientLimit data (CategoryTheory.eqToIso hA).toAlgEquiv S₀ (u l)) ∧
        (∀ l m, ∃ N : ℕ, ∀ n ≥ N, u l ^ n ∈ F m) := by
  letI := laur.commRing
  letI := laur.algebra
  intro grading 𝒜 F hG hpos hfin τ z a Q b hcoords S₀ h1 j hj
  exact bulkLinear_basis_conditions laur data phi deg hphi bs δ hbs (CategoryTheory.eqToIso hA).toAlgEquiv
    grading 𝒜 F hG hpos hfin b (hcoords.curve_and_bulk hA).2 S₀
    (isConeBulkCoefficientLimit_bulk_of_coordinates laur data A hA τ z a Q b hcoords S₀ h1) j hj

end HodgeAtoms
