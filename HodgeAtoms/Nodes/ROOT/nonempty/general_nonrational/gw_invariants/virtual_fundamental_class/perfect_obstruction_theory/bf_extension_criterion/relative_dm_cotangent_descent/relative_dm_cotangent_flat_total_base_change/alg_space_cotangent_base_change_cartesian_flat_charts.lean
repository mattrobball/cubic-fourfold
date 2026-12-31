module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_tor_independent_flat_charts

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Cartesian cotangent base change for a map between representable flat charts over `S`.
The source chart `U₀` is étale over `X ×_S V₀`. Flatness of `V₀ → S` and `V'₀ → S` makes
both products with `X` underived, so the square is Tor-independent even when the
transition map `q : V'₀ → V₀` is not flat. -/
@[blueprint "alg_space_cotangent_base_change_cartesian_flat_charts"]
theorem algSpaceCotangentBaseChange_isIso_of_cartesian_flatCharts
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    (hcart : IsPullback pr1.hom gZ.hom d.hom q.hom)
    (π : (ofAlgSpace V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (π' : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hπ : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) π)
    (hπ' : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) π')
    (hq : Nonempty (SpaceMap q ≫ π ≅ π'))
    (r : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (twoFibreProductStack f π).toSchPseudofunctor)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrSnd : Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅ SpaceMap d))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap gZ
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap pr1
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let f₁ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
    let f₂ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw)
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂ := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θ := etaleRingedToposTwoCellIso hV₀ hZ₀ e₀
    ∀ (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso (ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ δ₁ hδ₁
  let W₀ : AlgSpace.{u} := ⟨pullback d.hom q.hom,
    isAlgebraicSpace_pullback d.hom q.hom U₀.property V'₀.property V₀.property⟩
  let prW : W₀ ⟶ U₀ := ObjectProperty.homMk (pullback.fst d.hom q.hom)
  let gW : W₀ ⟶ V'₀ := ObjectProperty.homMk (pullback.snd d.hom q.hom)
  have hw1W : prW ≫ d = gW ≫ q :=
    InducedCategory.hom_ext pullback.condition
  let eZW : Z₀.obj ≅ pullback d.hom q.hom := hcart.isoPullback
  let liftHom : Z₀ ⟶ W₀ := ObjectProperty.homMk eZW.hom
  let liftInv : W₀ ⟶ Z₀ := ObjectProperty.homMk eZW.inv
  have hliftHomInv : liftHom ≫ liftInv = 𝟙 Z₀ :=
    InducedCategory.hom_ext eZW.hom_inv_id
  have hliftInvHom : liftInv ≫ liftHom = 𝟙 W₀ :=
    InducedCategory.hom_ext eZW.inv_hom_id
  let liftIso : Z₀ ≅ W₀ := ⟨liftHom, liftInv, hliftHomInv, hliftInvHom⟩
  have hlift : IsEtaleSpaceHom liftHom := iso_isEtaleSpaceHom liftIso
  have hw2raw : liftHom ≫ gW = gZ :=
    InducedCategory.hom_ext hcart.isoPullback_hom_snd
  have hw2 : liftHom ≫ gW = gZ ≫ 𝟙 V'₀ :=
    hw2raw.trans (Category.comp_id gZ).symm
  have hp_eq : pr1 = liftHom ≫ prW := by
    apply InducedCategory.hom_ext
    show pr1.hom = eZW.hom ≫ pullback.fst d.hom q.hom
    rw [hcart.isoPullback_hom_fst]
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace W₀).toSchPseudofunctor))) := by
    let R := ringCatSheaf (structureSheafCommRing (ofAlgSpace W₀).toSchPseudofunctor)
    let M := SheafOfModules.{u + 1} R
    let _ := derivedSheafLocallySmall R
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M))
  let hW₀ := algebraicSpace_isDeligneMumford W₀
  let gWm : (ofAlgSpace W₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    SpaceMap gW
  let prWm : (ofAlgSpace W₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor :=
    SpaceMap prW
  let liftm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace W₀).toSchPseudofunctor :=
    SpaceMap liftHom
  let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    SpaceMap (𝟙 V'₀)
  let f₁c : (ofAlgSpace W₀).toSchPseudofunctor ⟶
      (ofAlgSpace V₀).toSchPseudofunctor := prWm.vcomp dm
  let f₂c : (ofAlgSpace W₀).toSchPseudofunctor ⟶
      (ofAlgSpace V₀).toSchPseudofunctor := gWm.vcomp qm
  let e₁c : f₁c ≅ f₂c := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : W₀ ⟶ V₀ => k.hom) hw1W)
  let s₁c := etaleRingedToposCompositionIso dm prWm hV₀ hU₀ hW₀
  let s₂c := etaleRingedToposCompositionIso qm gWm hV₀ hV'₀ hW₀
  let θc := etaleRingedToposTwoCellIso hV₀ hW₀ e₁c
  let δ₁' := (ringedToposIsoSymm s₁c).trans (θc.trans s₂c)
  have hδ₁' : ∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
      δ₁'.toGeometricIso.alpha.hom.app A =
        s₁c.toGeometricIso.alpha.inv.app A ≫
        θc.toGeometricIso.alpha.hom.app A ≫
        s₂c.toGeometricIso.alpha.hom.app A := by
    intro A
    simp [δ₁', Sheaf.RingedToposMorphism.Iso.trans_alpha,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
  have iso1 : IsIso (ringedToposCotangentBaseChange.{u + 1} rd
      (inducedEtaleRingedToposMorphism gWm hV'₀ hW₀) rq
      (inducedEtaleRingedToposMorphism prWm hU₀ hW₀) δ₁') := by
    refine algSpaceCotangentBaseChange_isIso_of_model_isIso d gW prW q hw1W
      (IsPullback.of_hasPullback d.hom q.hom) ?_ δ₁' hδ₁'
    intro S₀ B hS₀ hU0m hV0m hZ0m hV'0m AU AV AV' aU haU hAU hAU0
      aV haV hAV hAV0 aV' haV' hAV' hAV'0 PU PV' aPU haPU hPU hPU0
      aPV' haPV' hPV' hPV'0
    let Um0 : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj, hU0m⟩
    let V0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj, hV0m⟩
    let Z0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ W₀.obj, hZ0m⟩
    let V'0m : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ :=
      ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj, hV'0m⟩
    let dm2 : Um0 ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft d.hom)
    let gZm2 : Z0m ⟶ V'0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft gW.hom)
    let pr1m2 : Z0m ⟶ Um0 :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft prW.hom)
    let qm2 : V'0m ⟶ V0m :=
      ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft q.hom)
    have hwmodel : pr1m2 ≫ dm2 = gZm2 ≫ qm2 := by
      apply ObjectProperty.hom_ext
      show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft prW.hom ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft d.hom =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft gW.hom ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft q.hom
      rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
      exact congrArg _ (congrArg (fun k : W₀ ⟶ V₀ => k.hom) hw1W)
    have hpresh : IsPullback pr1m2.hom gZm2.hom dm2.hom qm2.hom :=
      IsPullback.of_forall_isPullback_app (fun Y =>
        (IsPullback.of_hasPullback d.hom q.hom).map
          ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.obj Y)))
    have hpb : IsPullback pr1m2 gZm2 dm2 qm2 :=
      IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ hpresh.w) hpresh
    have hTor : Stacks.AlgebraicGeometry.Space.TorIndependent V'0m.property Um0.property
        V0m.property qm2.hom dm2.hom :=
      algSpace_torIndependent_of_flatCharts hX hS d gW prW q hw1W
        (IsPullback.of_hasPullback d.hom q.hom) π π' hπ hπ' hq r hr hrSnd
        hU0m hV0m hV'0m
        aU haU hAU hAU0 aV haV hAV hAV0 aV' haV' hAV' hAV'0
        aPU haPU hPU hPU0 aPV' haPV' hPV' hPV'0
    exact Stacks.AlgebraicGeometry.Space.isIso_modelCotangentBaseChangeMap hpb hTor
  let f₁e : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
      (ofAlgSpace V'₀).toSchPseudofunctor := liftm.vcomp gWm
  let f₂e : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
      (ofAlgSpace V'₀).toSchPseudofunctor := gZm.vcomp idm
  let e₂e : f₁e ≅ f₂e := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : Z₀ ⟶ V'₀ => k.hom) hw2)
  let s₁e := etaleRingedToposCompositionIso gWm liftm hV'₀ hW₀ hZ₀
  let s₂e := etaleRingedToposCompositionIso idm gZm hV'₀ hV'₀ hZ₀
  let θe := etaleRingedToposTwoCellIso hV'₀ hZ₀ e₂e
  let δ₂ := (ringedToposIsoSymm s₁e).trans (θe.trans s₂e)
  have hδ₂ : ∀ A : Sheaf (etaleTopology (ofAlgSpace V'₀).toSchPseudofunctor) (Type (u + 1)),
      δ₂.toGeometricIso.alpha.hom.app A =
        s₁e.toGeometricIso.alpha.inv.app A ≫
        θe.toGeometricIso.alpha.hom.app A ≫
        s₂e.toGeometricIso.alpha.hom.app A := by
    intro A
    simp [δ₂, Sheaf.RingedToposMorphism.Iso.trans_alpha,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
  have iso2 := algSpaceCotangentBaseChange_isIso_of_etale_lift
    gW gZ liftHom (𝟙 V'₀) hw2 rfl hlift δ₂ hδ₂
  exact algSpaceCotangentBaseChange_isIso_of_paste
    d gW gZ prW q liftHom (𝟙 V'₀) pr1 hw1W hw2 hp_eq q
    (Category.id_comp q).symm hw δ₁' hδ₁' δ₂ hδ₂ iso1 iso2 δ₁ hδ₁

end HodgeAtoms.Stack
