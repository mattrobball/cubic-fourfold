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
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_cartesian_flat_charts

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

/-- Cartesian cotangent base change for a map between smooth charts over S.
The source chart is étale over the pullback of X. Smoothness over S makes
both products with X underived, so the square is Tor-independent even when
the transition q is not flat. -/
@[blueprint "alg_space_base_map_flat_of_smooth_charts"]
theorem algSpaceCotangentBaseChange_isIso_of_cartesian_smoothCharts
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    (hcart : IsPullback pr1.hom gZ.hom d.hom q.hom)
    (π : (ofAlgSpace V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (π' : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π)
    (hπ' : IsRepresentableWith (HoldsViaSome @Smooth) π')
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
  have hπflat : IsRepresentableWith (HoldsViaSome @Flat) π := by
    obtain ⟨hF, hG, hrep⟩ := hπ
    refine ⟨hF, hG, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hrep T t
    obtain ⟨e, he⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨e, ?_⟩⟩
    haveI : Smooth (yoneda.preimage (e.a ≫ R.toBase)) := he
    exact AlgebraicGeometry.instFlatOfSmooth _
  have hπ'flat : IsRepresentableWith (HoldsViaSome @Flat) π' := by
    obtain ⟨hF, hG, hrep⟩ := hπ'
    refine ⟨hF, hG, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hrep T t
    obtain ⟨e, he⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨e, ?_⟩⟩
    haveI : Smooth (yoneda.preimage (e.a ≫ R.toBase)) := he
    exact AlgebraicGeometry.instFlatOfSmooth _
  exact algSpaceCotangentBaseChange_isIso_of_cartesian_flatCharts hX hS d gZ pr1 q hw
    hcart π π' hπflat hπ'flat hq r hr hrSnd

end HodgeAtoms.Stack
