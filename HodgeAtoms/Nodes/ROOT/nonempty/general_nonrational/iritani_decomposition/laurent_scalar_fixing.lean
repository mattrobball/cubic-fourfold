module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Order

public section

namespace HodgeAtoms

open CategoryTheory
open BlowupCoefficientRings

/-- A complex-algebra endomorphism fixes every Laurent scalar of the actual
completed Laurent cone-and-bulk algebra: there is a presentation of `T` as the
degreewise completion with scalar map `s : K → T` (as in
`LaurentConeBulkActual`), and `σ` fixes every `s f`. -/
@[blueprint "laurent_scalar_fixing"]
def IsLaurentScalarFixing
    (T : Type) [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    (C : Type) [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T)
    (σ : T →ₐ[ℂ] T) : Prop :=
  ∃ (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (_ : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (_ : data = @coneBulkGradedCompletion ℂ inferInstance
      laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
      laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 C inferInstance degC wt hwt d)
    (s : laur.1 → T),
    LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b ∧
    HEq s (laurentConeBulkScalar degA laur C degC wt d data) ∧
    ∀ f : laur.1, σ (s f) = s f

end HodgeAtoms
