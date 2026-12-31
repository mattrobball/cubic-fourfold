module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.FieldTheory.PurelyInseparable.Basic

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The two Laurent exponent lattices of the finite-slice parameter maps, tested at every curve
and super-bulk monomial in the common cone completion with `a = 𝔮^(-1/𝔰)`. The degree and
`z`-independence of the parameters are expressed separately by `IritaniDegreeTwoClause`. -/
@[blueprint "iritani_parameter_laurent_support"]
structure IritaniParameterLaurentSupport {R : Type} [CommRing R] (r : ℕ) (hr : 2 ≤ r)
    {GS : ℤ → Submodule R (blowupLaurent R (r : ℤ)).1}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R (blowupLaurent R (r : ℤ)).1 GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A] (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    {ιX ιZ : Type*} (τ : ιX → A) (ς : Fin (r - 1) → ιZ → A) : Prop where
  /-- The base parameter has only powers of `𝔮⁻¹ = a^𝔰` at `z = 0`. -/
  baseLaurent : ∀ l c mb (k : ℤ),
    ¬ (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) ∣ k →
    (blowupLaurent R (r : ℤ)).2.2.2.2.1.2.2 0 k
      (coneBulkCoefficient data c mb (e (τ l))) = 0
  /-- A center parameter has only powers of `𝔮^(-1/(r-1)) = a^(𝔰/(r-1))` at `z = 0`. -/
  centerLaurent : ∀ j l c mb (k : ℤ),
    ¬ ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) / (r - 1) : ℕ) : ℤ) ∣ k →
    (blowupLaurent R (r : ℤ)).2.2.2.2.1.2.2 0 k
      (coneBulkCoefficient data c mb (e (ς j l))) = 0

end HodgeAtoms
