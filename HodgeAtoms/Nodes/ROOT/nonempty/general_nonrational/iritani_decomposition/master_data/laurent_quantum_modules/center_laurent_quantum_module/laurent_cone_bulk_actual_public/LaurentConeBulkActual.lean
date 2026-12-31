module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings


set_option cleanup.letToHave false in
/-- `T`, its topology `τ` and `z`, `a`, `Q`, `b` are the actual degreewise completed Laurent
cone-and-bulk algebra and its coordinates, and the five operators act on its Laurent scalars by
the stated changes of the coefficients of `z^j a^k`. -/
@[blueprint "laurent_cone_bulk_actual"]
def LaurentConeBulkActual
    (T : Type) [Ring T] [Algebra ℂ T] (τ : TopologicalSpace T)
    (C : Type) [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T)
    (reflect parity zEuler : T →ₗ[ℂ] T)
    (bulkDerivative : {k : ℕ // 0 < k} → T →ₗ[ℂ] T)
    (curveDerivation : (C →+ ℂ) → ℂ → T →ₗ[ℂ] T) : Prop :=
  ∃ (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (_ : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (_ : data = @coneBulkGradedCompletion ℂ inferInstance
      laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
      laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 C inferInstance degC wt hwt d)
    (s : laur.1 → T) (c : ℕ → ℤ → laur.1 → ℂ)
    (_ : c = fun j k f => laur.2.2.2.2.1.2.2 j k f),
    LaurentConeBulkCoordinatesOn degA laur C degC wt d data (AlgCat.of ℂ T) τ z a Q b ∧
    HEq s (laurentConeBulkScalar degA laur C degC wt d data) ∧
    (∀ f : laur.1, ∃ f' : laur.1,
      (∀ j k, c j k f' = (-1 : ℂ) ^ j * c j k f) ∧ reflect (s f) = s f') ∧
    (∀ f : laur.1, parity (s f) = s f) ∧
    (∀ f : laur.1, ∃ f' : laur.1,
      (∀ j k, c j k f' = (j : ℂ) * c j k f) ∧ zEuler (s f) = s f') ∧
    (∀ l (f : laur.1), bulkDerivative l (s f) = 0) ∧
    (∀ χ w (f : laur.1), ∃ f' : laur.1,
      (∀ j k, c j k f' = ((k : ℂ) * w) * c j k f) ∧ curveDerivation χ w (s f) = s f')

end HodgeAtoms
