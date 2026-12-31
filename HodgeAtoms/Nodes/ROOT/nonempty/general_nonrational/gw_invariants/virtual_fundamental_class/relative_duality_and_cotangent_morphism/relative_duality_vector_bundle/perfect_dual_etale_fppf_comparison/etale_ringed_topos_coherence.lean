module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_section_pair_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_inverse_image_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_structure_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The identity, composition and invertible 2-cell comparisons for the induced
étale topos morphisms intertwine the structure-sheaf maps. For an invertible 2-cell,
the inverse-image comparison extends the induced map on section pairs by left Kan extension
along the universe-lifted Yoneda embedding. -/
@[blueprint "etale_ringed_topos_coherence"]
theorem etaleRingedToposCoherence :
    (∀ (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X),
      (etaleRingedToposIdentityIso X hX).toGeometricIso.alpha = etaleIdentityInverseImageIso hX) ∧
    (∀ {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
      (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
      (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y),
      (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.alpha =
        etaleCompositionGeometricInverseImageIso f g hX hY hZ) ∧
    (∀ {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
      {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g),
      ∃ (e : Sheaf.RingedToposMorphism.Iso
          (inducedEtaleRingedToposMorphism f hX hY)
          (inducedEtaleRingedToposMorphism g hX hY))
        (β : sectionPairFunctor f hX hY ≅ sectionPairFunctor g hX hY),
        (∀ V W (s : (sectionPairPresheaf f V hX hY).obj (op W)),
          ((β.hom.app V).hom.app (op W)) s =
            ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v α⟩) ∧
        e.toGeometricIso.alpha = Functor.isoWhiskerLeft
          (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
          (uliftYoneda.{u + 1}.lan.mapIso β)) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => etaleRingedToposCompositionIso_toGeometricIso_alpha _ _ _ _ _, ?_⟩
  intro X Y hX hY f g α
  obtain ⟨β, hβ⟩ := etaleTwoCellSectionPairIso hX hY α
  obtain ⟨a, ha⟩ := etaleTwoCellInverseImageIso hX hY β
  refine ⟨Sheaf.RingedToposMorphism.Iso.mk (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a)
    (etaleTwoCellStructureCompatibility hX hY α β hβ a ha), β, hβ, ?_⟩
  rw [Sheaf.RingedToposMorphism.Iso.mk_toGeometricIso]
  exact ha

end HodgeAtoms.Stack
