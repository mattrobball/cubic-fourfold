module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Under an algebra isomorphism `e` from `A` to a cone-bulk completion `S[[M, b]]` for which the
bigrading of `A` is the actual one (`IsActualConeBulkStructure`), the restriction to `Q = b = 0`
(`coneBulkZeroRestriction`) sends an element of degree `w` (any parity) whose quotient classes have
coefficients in a submodule `S₀ ⊆ S` (`IsConeBulkCoefficientLimit`) into the degree-`w` piece of `S`
and into `S₀`. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded"]
theorem coneBulkZeroRestriction_mem_of_degree
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A)
    (F : ℕ → Ideal A) (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (S₀ : Submodule R S) (w : ℤ) (x : A) (hx : x ∈ ⨆ p : ZMod 2, grading (w, p))
    (hS₀ : IsConeBulkCoefficientLimit data e S₀ x) :
    coneBulkZeroRestriction data (e x) ∈ GS w ∧ coneBulkZeroRestriction data (e x) ∈ S₀ :=
  ⟨coneBulkZeroRestriction_mem_grading_of_degree data e grading 𝒜 F hstruct w x hx,
    coneBulkZeroRestriction_mem_of_isConeBulkCoefficientLimit data e S₀ x hS₀⟩

end HodgeAtoms.BlowupCoefficientRings
