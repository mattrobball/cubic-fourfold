module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public section
open CategoryTheory MonoidalCategory MonoidalClosed
namespace HodgeAtoms
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
/-- The dual comparison is the internal-Hom comparison followed by the unit map. -/
theorem monoidalInternalDualComparison_eq (F : C ⥤ D) [F.Monoidal] (P : C) :
    monoidalInternalDualComparison F P =
      (F.ihomComparison P).app (𝟙_ C) ≫ (ihom (F.obj P)).map (Functor.OplaxMonoidal.η F) := rfl
end HodgeAtoms
