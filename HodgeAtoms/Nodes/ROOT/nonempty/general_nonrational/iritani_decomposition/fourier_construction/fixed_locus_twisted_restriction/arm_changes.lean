module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.has_comparison
import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Every strict comparison induces change-of-group cells when one does.
The fibre formula determines the comparison before any change of group. -/
theorem bigJFixed_arm_changes {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val} {s : StrictSliceGroupAction T X.val}
    {act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase}
    (H : HasStrictCoherentComparison X B s act)
    {θ} (hθ : IsStrictCoherentActionComparison B s act.smul θ)
    (G : Grp (Over S)) (ρ : G.X ⟶ T.X) [IsMonHom ρ] (L : FppfSliceStack S)
    (α : (trivialCoherentAction (yonedaGrp.obj T) L.val).action ⟶ B.action) :
    HasChangeGroupCells ρ
      (coherentActionUnderlyingMap T L (trivialCoherentAction (yonedaGrp.obj T) L.val) X B α)
      act (coherentFixingCell T L X B α) θ := by
  obtain ⟨φ, hφ, cells⟩ := (hasStrictCoherentComparison_iff X B s act).mp H
  have same : θ = φ := by
    have a := (IsStrictCoherentActionComparison_def B s act.smul θ).mp hθ
    have b := (IsStrictCoherentActionComparison_def B s act.smul φ).mp hφ
    apply Iso.ext
    ext ⟨⟨V⟩⟩ z
    refine Subtype.ext ?_
    exact (sliceExtensionTotalComparison_map_vertical X.val
      ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z)).symm.trans
        ((eq_of_heq ((a V z).trans (b V z).symm)).trans
          (sliceExtensionTotalComparison_map_vertical X.val
            ((φ.hom.as.app ⟨op V⟩).toNatTrans.app z)))
  subst θ
  exact cells G ρ inferInstance L α

end HodgeAtoms
