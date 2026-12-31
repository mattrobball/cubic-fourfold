module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The cone-bulk zero restriction on an algebra `A` identified with the completed algebra of
Laurent cone-bulk coordinates with positive weights off zero is unchanged by a linear
substitution of the bulk coordinates: when `σ` is continuous for the coordinate topology,
fixes every element killed by all bulk derivatives of `ops`, and sends each `b k` to the
linear substitution `bulkLinearSubstitution b j M k` with injective labels `j`, the zero
restriction of `σ x` equals that of `x`. -/
@[blueprint "zero_restriction_invariant_generic"]
theorem coneBulkZeroRestrictionOfEq_linearSubstitution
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
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (hj : Function.Injective j)
    (σ : A →ₐ[ℂ] A)
    (hσcont : @Continuous A A τ τ σ)
    (hσfix : ∀ y : A, (∀ k, ops.bulkDerivative k y = 0) → σ y = y)
    (hσb : ∀ k, σ (b k) = bulkLinearSubstitution b j M k)
    (x : A) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkZeroRestrictionOfEq data hA (σ x) =
      coneBulkZeroRestrictionOfEq data hA x := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  exact coneBulkZeroRestrictionOfEq_linearSubstitution_of_generators data hwt hA
    hcoords.2.1 hcoords.2.2.2.2.2
    (laurentConeBulkGenerators_bulk degA laur C degC wt d data)
    ops j M hj σ hσcont hσfix hσb x

end HodgeAtoms
