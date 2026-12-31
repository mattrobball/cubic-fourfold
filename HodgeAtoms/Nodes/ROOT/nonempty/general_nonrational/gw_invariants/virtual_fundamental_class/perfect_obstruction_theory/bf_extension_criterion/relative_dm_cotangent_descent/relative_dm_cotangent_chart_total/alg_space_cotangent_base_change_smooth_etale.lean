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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_base_map_flat_of_smooth_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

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

/-- For a commuting square of algebraic spaces `(d, d', q, p)` where `V₀ → S` and
`V'₀ → S` are representable smooth charts of an algebraic stack `S` intertwined by `q`,
`U₀` admits a representable étale map to `X ×_S V₀` over `d`, and the induced map
`U'₀ → U₀ ×_{V₀} V'₀` is étale, the small-étale ringed-topos cotangent base-change map
for the canonical 2-isomorphism is invertible. -/
@[blueprint "alg_space_cotangent_base_change_smooth_etale"]
theorem algSpaceCotangentBaseChange_isIso_of_smoothBase_etaleSource
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {U₀ V₀ U'₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (d' : U'₀ ⟶ V'₀) (p : U'₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : p ≫ d = d' ≫ q)
    (π : (ofAlgSpace V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (π' : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π)
    (hπ' : IsRepresentableWith (HoldsViaSome @Smooth) π')
    (hq : Nonempty (SpaceMap q ≫ π ≅ π'))
    (r : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (twoFibreProductStack f π).toSchPseudofunctor)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrSnd : Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅ SpaceMap d))
    (hlift : IsEtaleSpaceHom
      (ObjectProperty.homMk (pullback.lift p.hom d'.hom (congrArg InducedCategory.Hom.hom hw)) :
        U'₀ ⟶ ⟨pullback d.hom q.hom,
          isAlgebraicSpace_pullback d.hom q.hom U₀.property V'₀.property V₀.property⟩))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U'₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap d'
    let pm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap p
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let f₁ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pm.vcomp dm
    let f₂ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := d'm.vcomp qm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : U'₀ ⟶ V₀ => k.hom) hw)
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rd' := inducedEtaleRingedToposMorphism d'm hV'₀ hU'₀
    let rp := inducedEtaleRingedToposMorphism pm hU₀ hU'₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso dm pm hV₀ hU₀ hU'₀
    let s₂ := etaleRingedToposCompositionIso qm d'm hV₀ hV'₀ hU'₀
    let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ e₀
    ∀ (δ₀ : Sheaf.RingedToposMorphism.Iso (rd.comp rp) (rq.comp rd')),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₀.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso (ringedToposCotangentBaseChange.{u + 1} rd rd' rq rp δ₀) := by
  intro hU₀ hV₀ hU'₀ hV'₀ dm d'm pm qm f₁ f₂ e₀ rd rd' rp rq s₁ s₂ θ δ₀ hδ₀
  let Z₀ : AlgSpace.{u} := ⟨pullback d.hom q.hom,
    isAlgebraicSpace_pullback d.hom q.hom U₀.property V'₀.property V₀.property⟩
  let pr1 : Z₀ ⟶ U₀ := ObjectProperty.homMk (pullback.fst d.hom q.hom)
  let gZ : Z₀ ⟶ V'₀ := ObjectProperty.homMk (pullback.snd d.hom q.hom)
  let liftHom : U'₀ ⟶ Z₀ := ObjectProperty.homMk
    (pullback.lift p.hom d'.hom (congrArg InducedCategory.Hom.hom hw))
  have hw1 : pr1 ≫ d = gZ ≫ q :=
    InducedCategory.hom_ext pullback.condition
  have hw2raw : liftHom ≫ gZ = d' :=
    InducedCategory.hom_ext (pullback.lift_snd _ _ _)
  have hw2 : liftHom ≫ gZ = d' ≫ 𝟙 V'₀ := by simp [hw2raw]
  have hp : p = liftHom ≫ pr1 :=
    (InducedCategory.hom_ext (pullback.lift_fst _ _ _)).symm
  have hcart : IsPullback pr1.hom gZ.hom d.hom q.hom :=
    IsPullback.of_hasPullback d.hom q.hom
  have hliftHom : IsEtaleSpaceHom liftHom := hlift
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor))) := by
    let R := ringCatSheaf (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)
    let M := SheafOfModules.{u + 1} R
    let _ := derivedSheafLocallySmall R
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M))
  let hZ₀ := algebraicSpace_isDeligneMumford Z₀
  let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    SpaceMap gZ
  let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor :=
    SpaceMap pr1
  let liftm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace Z₀).toSchPseudofunctor :=
    SpaceMap liftHom
  let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    SpaceMap (𝟙 V'₀)
  let f₁c : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
      (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
  let f₂c : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
      (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
  let e₁c : f₁c ≅ f₂c := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw1)
  let s₁c := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
  let s₂c := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
  let θc := etaleRingedToposTwoCellIso hV₀ hZ₀ e₁c
  let δ₁ := (ringedToposIsoSymm s₁c).trans (θc.trans s₂c)
  have hδ₁ : ∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
      δ₁.toGeometricIso.alpha.hom.app A =
        s₁c.toGeometricIso.alpha.inv.app A ≫
        θc.toGeometricIso.alpha.hom.app A ≫
        s₂c.toGeometricIso.alpha.hom.app A := by
    intro A
    simp [δ₁, Sheaf.RingedToposMorphism.Iso.trans_alpha,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
  have iso1 := algSpaceCotangentBaseChange_isIso_of_cartesian_smoothCharts
    (f := f) hX hS d gZ pr1 q hw1 hcart π π' hπ hπ' hq r hr hrSnd δ₁ hδ₁
  let f₁e : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
      (ofAlgSpace V'₀).toSchPseudofunctor := liftm.vcomp gZm
  let f₂e : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
      (ofAlgSpace V'₀).toSchPseudofunctor := d'm.vcomp idm
  let e₂e : f₁e ≅ f₂e := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : U'₀ ⟶ V'₀ => k.hom) hw2)
  let s₁e := etaleRingedToposCompositionIso gZm liftm hV'₀ hZ₀ hU'₀
  let s₂e := etaleRingedToposCompositionIso idm d'm hV'₀ hV'₀ hU'₀
  let θe := etaleRingedToposTwoCellIso hV'₀ hU'₀ e₂e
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
    gZ d' liftHom (𝟙 V'₀) hw2 rfl hliftHom δ₂ hδ₂
  exact algSpaceCotangentBaseChange_isIso_of_paste
    d gZ d' pr1 q liftHom (𝟙 V'₀) p hw1 hw2 hp q (Category.id_comp q).symm hw δ₁ hδ₁ δ₂ hδ₂ iso1 iso2 δ₀ hδ₀

end HodgeAtoms.Stack
