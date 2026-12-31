module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import Mathlib.Algebra.Homology.Monoidal
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackId_exists.monoidal.canonical.direct_image_mu
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackId_exists.monoidal.canonical.direct_image_eps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed


import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.left_adjoint_id_iso_unit
import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.left_adjoint_id_iso_tensor

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

/-- The canonical module-pullback identity isomorphism, the left-adjoint mate of module direct
image along the étale identity 2-isomorphism followed by the identity identification, is monoidal. -/
@[blueprint "HodgeAtoms.dmModulePullbackId_exists_monoidal_canonical"]
theorem dmModulePullbackId_exists_monoidal_canonical {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z) :
    letI := Sheaf.modulePullbackMonoidal (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)
    NatTrans.IsMonoidal (Adjunction.leftAdjointIdIso (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ))
      ((Sheaf.moduleDirectImageTwoIso (etaleRingedToposIdentityIso Z hZ)).symm ≪≫
        Sheaf.moduleDirectImageIdIso (structureSheafCommRing Z.toSchPseudofunctor))).hom := by
  let := Sheaf.modulePullbackMonoidal (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)
  let := Sheaf.moduleDirectImageLaxMonoidal (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)
  refine { unit := ?_, tensor := fun M N => ?_ }
  · exact Adjunction.leftAdjointIdIso_ε_of_right_ε (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)) rfl _
      (Sheaf.moduleDirectImageTwoIsoIdIso_ε (etaleRingedToposIdentityIso Z hZ))
  · refine (Adjunction.leftAdjointIdIso_μ_of_right_μ (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor) (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id Z.toSchPseudofunctor) hZ hZ)) (fun _ _ => rfl) _
      (Sheaf.moduleDirectImageTwoIsoIdIso_μ (etaleRingedToposIdentityIso Z hZ)) M N).trans ?_
    exact (Category.comp_id _).symm

end HodgeAtoms
