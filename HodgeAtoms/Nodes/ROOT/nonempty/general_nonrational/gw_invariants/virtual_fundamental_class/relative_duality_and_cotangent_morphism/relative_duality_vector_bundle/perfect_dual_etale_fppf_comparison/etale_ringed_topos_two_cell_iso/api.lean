module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The inverse-image part of the canonical comparison is the Kan extension of the
section-pair comparison induced by whiskering the given two-cell. -/
theorem etaleRingedToposTwoCellIso_toGeometricIso
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f ≅ g) :
    ∃ β : sectionPairFunctor f hX hY ≅ sectionPairFunctor g hX hY,
      (∀ V W (s : (sectionPairPresheaf f V hX hY).obj (op W)),
        ((β.hom.app V).hom.app (op W)) s =
          ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso W.v γ⟩) ∧
      (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso =
        RingedToposMorphism.geometricIsoFromInverseImage
          (Functor.isoWhiskerLeft
            (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
            (uliftYoneda.{u + 1}.lan.mapIso β)) := by
  refine ⟨_, fun V W s => rfl, rfl⟩

end HodgeAtoms.Stack
