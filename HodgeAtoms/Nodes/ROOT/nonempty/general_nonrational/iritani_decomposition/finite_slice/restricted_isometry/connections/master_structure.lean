module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_chain_rule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading

/-!
The gradings, the filtration, the topology and the operators of a completed cone-bulk ring with its
canonical generators.
-/

public section

open CategoryTheory
open scoped BigOperators TensorProduct DirectSum

set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

/-- A completed cone-bulk ring has its gradings and filtration, and operators for its canonical
topology and generators. -/
theorem finiteSlice_master_structure
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {n : ℕ // 0 < n} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      C inferInstance degC wt hwt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let R := coneBulkCompletedAlgebra data
    let G := laurentConeBulkGenerators degA laur C degC wt d data
    ∃ (gr : ℤ × ZMod 2 → Submodule ℂ R) (_ : GradedRing gr) (_ : SupercommutativeAlgebra R gr)
      (U : ZMod 2 → Submodule ℂ R) (_ : GradedAlgebra U) (F : ℕ → Ideal R)
      (topR : TopologicalSpace R)
      (_ : LaurentConeBulkOperators R C d G.1 G.2.1 G.2.2.1 G.2.2.2),
      IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr U F ∧
      LaurentConeBulkCoordinatesOn degA laur C degC wt d data R topR G.1 G.2.1 G.2.2.1 G.2.2.2 := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro R G
  obtain ⟨st, -, hst, -⟩ := actualConeBulkSuperGrading_exists data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R))
  exact ⟨st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2,
    degreewiseCompletionTopology data.quotData,
    canonicalLaurentConeBulkOperators degA hdegA laur hlaur C degC wt hwt d data hdata,
    hst, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms
