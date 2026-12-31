module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import Mathlib.Algebra.Homology.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed


public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The module pullback along the identity of a Deligne–Mumford stack admits an
identification with the identity functor whose direct-image mate recovers the canonical étale
ringed-topos identity comparison. -/
@[blueprint "HodgeAtoms.dmModulePullbackId_exists_beta"]
theorem dmModulePullbackId_exists_beta {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z) :
    ∃ θ : Sheaf.modulePullback (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ) ≅ 𝟭 _,
      ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)),
        (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ))
            Adjunction.id θ.symm).hom.app M) =
        (etaleRingedToposIdentityIso Z hZ).toGeometricIso.beta.hom.app
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) := by
  let t := etaleRingedToposIdentityIso Z hZ
  let β' := (Sheaf.moduleDirectImageTwoIso t).symm ≪≫
    Sheaf.moduleDirectImageIdIso (structureSheafCommRing Z.toSchPseudofunctor)
  refine ⟨((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction
    (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ))
    Adjunction.id).symm β').symm, fun M => ?_⟩
  rw [Iso.symm_symm_eq, Equiv.apply_symm_apply]
  simp only [β', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
    Sheaf.moduleDirectImageTwoIso_inv_app_underlying,
    Sheaf.moduleDirectImageIdIso_hom_app_underlying]
  exact Category.comp_id _

end HodgeAtoms
