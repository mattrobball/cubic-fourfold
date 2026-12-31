module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.dmPresentationAugmentation_level_isIso
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- Étale invariance of the small-étale cotangent complex of algebraic spaces
along an étale lift (Stacks Tags 08R2, 08VF): for an étale morphism
`lift : U'₀ → Z₀` and `d' = lift ≫ gZ`, the derived pullback of the cotangent
complex of `gZ` along `lift` is the cotangent complex of `d'`, so the
ringed-topos cotangent base-change map of the square `(gZ, d', id, lift)` is
invertible. -/
@[blueprint "alg_space_cotangent_base_change_etale_lift"]
theorem algSpaceCotangentBaseChange_isIso_of_etale_lift
    {Z₀ V'₀ U'₀ : AlgSpace.{u}}
    (gZ : Z₀ ⟶ V'₀) (d' : U'₀ ⟶ V'₀) (lift : U'₀ ⟶ Z₀) (w : V'₀ ⟶ V'₀)
    (hw : lift ≫ gZ = d' ≫ w)
    (hwid : w = 𝟙 V'₀)
    (hlift : IsEtaleSpaceHom lift)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U'₀).toSchPseudofunctor)))] :
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap gZ
    let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap d'
    let liftm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace Z₀).toSchPseudofunctor := SpaceMap lift
    let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      SpaceMap w
    let f₁ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V'₀).toSchPseudofunctor := liftm.vcomp gZm
    let f₂ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V'₀).toSchPseudofunctor := d'm.vcomp idm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : U'₀ ⟶ V'₀ => k.hom) hw)
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rd' := inducedEtaleRingedToposMorphism d'm hV'₀ hU'₀
    let rlift := inducedEtaleRingedToposMorphism liftm hZ₀ hU'₀
    let rid := inducedEtaleRingedToposMorphism idm hV'₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso gZm liftm hV'₀ hZ₀ hU'₀
    let s₂ := etaleRingedToposCompositionIso idm d'm hV'₀ hV'₀ hU'₀
    let θ := etaleRingedToposTwoCellIso hV'₀ hU'₀ e₀
    ∀ (δ₂ : Sheaf.RingedToposMorphism.Iso (rgZ.comp rlift) (rid.comp rd')),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V'₀).toSchPseudofunctor) (Type (u + 1)),
        δ₂.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso (ringedToposCotangentBaseChange.{u + 1} rgZ rd' rid rlift δ₂) := by
  subst w
  intro hZ₀ hV'₀ hU'₀ gZm d'm liftm idm f₁ f₂ e₀ rgZ rd' rlift rid s₁ s₂ θ δ₂ _hδ₂
  -- The identity base change is smooth and fully faithful on each fibre.
  have hi : idm ≅ 𝟙 (ofAlgSpace V'₀).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMapId (AlgSpace.toPresheaf.obj V'₀)
  have hs : IsRepresentableWith (HoldsViaSome @Smooth) idm :=
    isRepresentableWith_of_iso hi.symm (stackIdentity_isRepresentableWithSmooth _)
  have hff (T : Scheme.{u}) :
      (idm.app ⟨op T⟩).toFunctor.Full ∧ (idm.app ⟨op T⟩).toFunctor.Faithful := by
    exact ⟨(Pseudofunctor.full_ofPresheafMap_app_iff
      (𝟙 (AlgSpace.toPresheaf.obj V'₀)) ⟨op T⟩).2 (fun _ _ h => h),
      Pseudofunctor.faithful_ofPresheafMap_app (𝟙 (AlgSpace.toPresheaf.obj V'₀)) _⟩
  -- Lift the commutative square to the 2-fibre product.
  let r : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
      (twoFibreProductStack gZm idm).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} gZm idm liftm d'm e₀
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gZm idm
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gZm idm
  let h₁ : r ≫ fst ≅ liftm :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} gZm idm liftm d'm e₀
  let h₂ : r ≫ snd ≅ d'm :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} gZm idm liftm d'm e₀
  have hr : IsRepresentableWith (HoldsViaSome @Etale) r := by
    refine isRepresentableWith_of_comp_fullyFaithful r fst
      (twoFibreProductStack gZm idm).isGroupoid ?_
      (isRepresentableWith_of_iso h₁.symm ((isEtaleSpaceHom_iff lift).mp hlift))
    intro T
    have hfull := (hff T).1
    have hfaithful := (hff T).2
    exact ⟨TauCeti.Stack.twoFiberProduct.full_fst_app gZm idm _,
      TauCeti.Stack.twoFiberProduct.faithful_fst_app gZm idm _⟩
  have hcoh : Bicategory.whiskerRightIso h₁ gZm ≪≫ e₀ =
      Bicategory.associator r fst gZm ≪≫
        Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} gZm idm) ≪≫
          (Bicategory.associator r snd idm).symm ≪≫
            Bicategory.whiskerRightIso h₂ idm := by
    -- The target algebraic space has discrete fibres, so parallel cells agree.
    apply CategoryTheory.Iso.ext
    ext T x
    exact (IsDiscrete.subsingleton _ _).elim _ _
  exact dmPresentationAugmentation_level_isIso_of_etale (f := gZm) hZ₀ hV'₀ d'
    liftm idm hs r hr h₁ h₂ e₀.symm hcoh δ₂

end HodgeAtoms.Stack
