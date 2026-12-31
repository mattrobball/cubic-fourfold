module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- A strong monoidal functor preserves the internal dual of a dualizable object. -/
@[blueprint "monoidal_internal_dual_comparison_is_iso"]
theorem monoidalInternalDualComparison_isIso
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (P E : C) [ExactPairing E P] :
    IsIso (monoidalInternalDualComparison F P) := by
  letI := F.ihomComparison_isIso_of_exactPairing E P
  unfold monoidalInternalDualComparison
  infer_instance

end HodgeAtoms
