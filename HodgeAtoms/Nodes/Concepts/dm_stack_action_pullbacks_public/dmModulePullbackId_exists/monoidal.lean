module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import Mathlib.Algebra.Homology.Monoidal
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackId_exists.monoidal.canonical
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

/-- An identification of the module pullback along the identity with the identity functor
whose direct-image mate recovers the canonical étale ringed-topos identity comparison is monoidal. -/
@[blueprint "HodgeAtoms.dmModulePullbackId_exists_monoidal"]
theorem dmModulePullbackId_exists_monoidal {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (θ : Sheaf.modulePullback (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ) ≅ 𝟭 _)
    (hθ : ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)),
        (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ))
            Adjunction.id θ.symm).hom.app M) =
        (etaleRingedToposIdentityIso Z hZ).toGeometricIso.beta.hom.app
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M)) :
    letI := Sheaf.modulePullbackMonoidal (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)
    NatTrans.IsMonoidal θ.hom := by
  let β' := (Sheaf.moduleDirectImageTwoIso (etaleRingedToposIdentityIso Z hZ)).symm ≪≫
    Sheaf.moduleDirectImageIdIso (structureSheafCommRing Z.toSchPseudofunctor)
  have hconj : conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)) Adjunction.id θ.symm = β' := by
    apply Iso.ext; apply NatTrans.ext; funext M
    apply (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map_injective
    rw [hθ M]
    simp only [β', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
      Sheaf.moduleDirectImageTwoIso_inv_app_underlying,
      Sheaf.moduleDirectImageIdIso_hom_app_underlying]
    exact (Category.comp_id _).symm
  have hθeq : θ = Adjunction.leftAdjointIdIso (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)) β' := by
    apply Iso.ext
    apply (conjugateEquiv Adjunction.id (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ))).injective
    rw [Adjunction.conjugateEquiv_leftAdjointIdIso_hom]
    have h := conjugateEquiv_comm (adj₁ := (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ))) (adj₂ := Adjunction.id)
      (α := θ.inv) (β := θ.hom) θ.hom_inv_id
    have h2 : conjugateEquiv (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)) Adjunction.id θ.inv = β'.hom :=
      congrArg Iso.hom hconj
    rw [h2] at h
    rw [← Category.id_comp (conjugateEquiv Adjunction.id (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)) θ.hom), ← β'.inv_hom_id,
      Category.assoc, h, Category.comp_id]
  subst hθeq
  exact dmModulePullbackId_exists_monoidal_canonical hZ

end HodgeAtoms
