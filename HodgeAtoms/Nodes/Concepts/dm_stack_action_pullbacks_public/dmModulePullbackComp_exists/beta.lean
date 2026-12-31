module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import Mathlib.Algebra.Homology.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed


public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Abstract form of the composition beta assertion: for ringed-topos morphisms
`φg : R → S`, `φf : S → T`, `φfg : R → T` and an invertible 2-morphism
`t : φfg ≅ φg.comp φf`, there is a composition isomorphism of module pullbacks whose
direct-image mate recovers the direct-image comparison of `t`. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_beta_aux"]
theorem dmModulePullbackComp_exists_beta_aux
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (φg : Sheaf.RingedToposMorphism R S) (φf : Sheaf.RingedToposMorphism S T)
    (φfg : Sheaf.RingedToposMorphism R T)
    (t : Sheaf.RingedToposMorphism.Iso φfg (φg.comp φf)) :
    ∃ θ : Sheaf.modulePullback R S φg ⋙ Sheaf.modulePullback S T φf ≅
        Sheaf.modulePullback R T φfg,
      ∀ M : SheafOfModules.{w} (ringCatSheaf T),
        (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{w})).map
          ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
            ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
              (Sheaf.modulePullbackDirectImageAdjunction S T φf)) θ).hom.app M) =
          t.toGeometricIso.beta.hom.app
            ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
              sheafCompose H (forget AddCommGrpCat.{w})).obj M) := by
  let β' := (Sheaf.moduleDirectImageTwoIso t).symm ≪≫
    (Sheaf.moduleDirectImageCompIso φg φf).symm
  refine ⟨(conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
    ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
      (Sheaf.modulePullbackDirectImageAdjunction S T φf))).symm β', fun M => ?_⟩
  rw [Equiv.apply_symm_apply]
  simp only [β', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
    Sheaf.moduleDirectImageTwoIso_inv_app_underlying,
    Sheaf.moduleDirectImageCompIso_inv_app_underlying]
  exact Category.comp_id _

/-- The composition of module pullbacks along composable morphisms of Deligne–Mumford stacks
admits an identification with the module pullback along the composite whose direct-image mate
recovers the canonical étale ringed-topos composition comparison. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_beta"]
theorem dmModulePullbackComp_exists_beta
    {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    ∃ θ : Sheaf.modulePullback (structureSheafCommRing W.toSchPseudofunctor)
          (structureSheafCommRing Z.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hW hZ) ⋙
        Sheaf.modulePullback (structureSheafCommRing Z.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism f hZ hY) ≅
        Sheaf.modulePullback (structureSheafCommRing W.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY),
      ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)),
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
              sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) :=
  dmModulePullbackComp_exists_beta_aux (inducedEtaleRingedToposMorphism g hW hZ)
    (inducedEtaleRingedToposMorphism f hZ hY)
    (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.vcomp f g) hW hY)
    (etaleRingedToposCompositionIso g f hW hZ hY)

end HodgeAtoms
