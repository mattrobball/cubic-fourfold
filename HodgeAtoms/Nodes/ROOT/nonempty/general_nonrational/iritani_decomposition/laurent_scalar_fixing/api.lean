module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.laurent_scalar_fixing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.laurent_scalar_fixing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Introduction lemma for `IsLaurentScalarFixing`: given a presentation of `T` as the actual
degreewise completed Laurent cone-and-bulk algebra (the same data as in the definition, with
scalar map `s` equal, up to `HEq`, to the canonical Laurent scalar map), if `σ` fixes every
`s f`, then `σ` is Laurent-scalar-fixing for `T` with these coordinates. -/
theorem isLaurentScalarFixing_intro
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {σ : T →ₐ[ℂ] T}
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance
      laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
      laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 C inferInstance degC wt hwt d)
    (s : laur.1 → T)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (hscalar : HEq s (laurentConeBulkScalar degA laur C degC wt d data))
    (hfix : ∀ f : laur.1, σ (s f) = s f) :
    IsLaurentScalarFixing T C d z a Q b σ :=
  ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata, s, hcoords, hscalar, hfix⟩

/-- Unfolding of `IsLaurentScalarFixing`: the predicate is the existence of a presentation
of `T` as the actual degreewise completed Laurent cone-and-bulk algebra together with a
scalar map that `σ` fixes. -/
theorem isLaurentScalarFixing_iff
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {σ : T →ₐ[ℂ] T} :
    IsLaurentScalarFixing T C d z a Q b σ ↔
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
        ∀ f : laur.1, σ (s f) = s f :=
  Iff.rfl

end HodgeAtoms
