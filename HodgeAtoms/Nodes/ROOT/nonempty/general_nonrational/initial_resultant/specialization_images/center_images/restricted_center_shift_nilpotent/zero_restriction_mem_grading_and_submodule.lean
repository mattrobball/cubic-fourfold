module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded.degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Under an algebra isomorphism `e` from `A` to a cone-bulk completion for which the bigrading
of `A` is the actual one, if `x` lies in the degree-`w` piece of the bigrading (either parity)
and the quotient classes of `e x` are represented by sums of pure tensors with scalar factor in
`S₀`, then the restriction of `e x` to `Q = b = 0` lies in the degree-`w` piece `GS w` of the
coefficient algebra and in `S₀`. -/
theorem coneBulkZeroRestriction_mem_grading_and_submodule
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ} (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A)
    (F : ℕ → Ideal A) (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (w : ℤ) (S₀ : Submodule R S) (x : A)
    (hx : x ∈ ⨆ p : ZMod 2, grading (w, p))
    (hlim : IsConeBulkCoefficientLimit data e S₀ x) :
    coneBulkZeroRestriction data (e x) ∈ GS w ∧ coneBulkZeroRestriction data (e x) ∈ S₀ :=
  ⟨coneBulkZeroRestriction_mem_grading_of_degree data e grading 𝒜 F hstruct w x hx,
    coneBulkZeroRestriction_mem_of_isConeBulkCoefficientLimit data e S₀ x hlim⟩

end HodgeAtoms.BlowupCoefficientRings
