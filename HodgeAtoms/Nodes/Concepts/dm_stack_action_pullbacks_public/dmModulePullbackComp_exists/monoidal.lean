module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import Mathlib.Algebra.Homology.Monoidal
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal.canonical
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

/-- A composition isomorphism of module pullbacks along composable morphisms of
Deligne–Mumford stacks whose direct-image mate recovers the canonical étale
ringed-topos composition comparison is monoidal. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_monoidal"]
theorem dmModulePullbackComp_exists_monoidal
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (θ : Sheaf.modulePullback (structureSheafCommRing W.toSchPseudofunctor)
          (structureSheafCommRing Z.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hW hZ) ⋙
        Sheaf.modulePullback (structureSheafCommRing Z.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism f hZ hY) ≅
        Sheaf.modulePullback (structureSheafCommRing W.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY))
    (hθ : ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)),
      (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology W.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv
          (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing W.toSchPseudofunctor)
            (structureSheafCommRing Y.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY))
          ((Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing W.toSchPseudofunctor)
            (structureSheafCommRing Z.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hW hZ)).comp
            (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism f hZ hY))) θ).hom.app M) =
        (etaleRingedToposCompositionIso g f hW hZ hY).toGeometricIso.beta.hom.app
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M)) :
    letI := Sheaf.modulePullbackMonoidal (structureSheafCommRing W.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hW hZ)
    letI := Sheaf.modulePullbackMonoidal (structureSheafCommRing Z.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism f hZ hY)
    letI := Sheaf.modulePullbackMonoidal (structureSheafCommRing W.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY)
    NatTrans.IsMonoidal θ.hom :=
  dmModulePullbackComp_exists_monoidal_canonical_aux (inducedEtaleRingedToposMorphism g hW hZ)
    (inducedEtaleRingedToposMorphism f hZ hY)
    (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY)
    (etaleRingedToposCompositionIso g f hW hZ hY) θ hθ

end HodgeAtoms
