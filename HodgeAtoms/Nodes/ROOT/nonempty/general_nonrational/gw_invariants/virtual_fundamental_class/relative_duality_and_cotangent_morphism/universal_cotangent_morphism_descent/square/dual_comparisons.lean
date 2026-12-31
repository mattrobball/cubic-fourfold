module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

/-- The two dual comparisons attached to an isomorphism of dualizable objects and a monoidal
functor are isomorphisms. -/
theorem cotangentDualComparisons_isIso
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalClosed C] [MonoidalClosed D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Monoidal] (P E : C) (Q T : D)
    [ExactPairing E P] [ExactPairing T Q] (a : F.obj P ⟶ Q) [IsIso a] :
    let v := HodgeAtoms.monoidalInternalDualComparison F P ≫
      (MonoidalClosed.pre (inv a)).app (𝟙_ D)
    IsIso v ∧ IsIso (TauCeti.doubleDualMap Q ≫ (MonoidalClosed.pre v).app (𝟙_ D)) := by
  haveI := HodgeAtoms.monoidalInternalDualComparison_isIso F P E
  haveI : IsIso (TauCeti.doubleDualMap Q) :=
    TauCeti.isIso_doubleDualMap_of_exactPairing T
  have hv : IsIso (HodgeAtoms.monoidalInternalDualComparison F P ≫
      (MonoidalClosed.pre (inv a)).app (𝟙_ D)) := by
    infer_instance
  refine ⟨hv, ?_⟩
  infer_instance

end HodgeAtoms.Stack
