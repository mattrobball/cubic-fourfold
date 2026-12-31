module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatObstructionBaseChangeCotangentModel
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.stalkwise_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_kflat_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.TorIndependentDerivedPullback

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

/-- Bridge from the StacksFrontier model cotangent base-change map to the
project small-étale ringed-topos cotangent base-change map for a Cartesian
square of algebraic spaces: if the model cotangent base-change map of the
restricted square is invertible for every scheme `S₀` and big fppf site over
`S₀` for which the four restrictions are algebraic spaces over `S₀` and
which contains the named étale atlas schemes of `U₀`, `V₀` and `V'₀`, of
the fibre products `U₀ ×_{V₀} AV` and `V'₀ ×_{V₀} AV`, and their products
with `S₀` (Stacks Tag 09DL for each restricted square), then the project cotangent
base-change map of the original square is invertible. A single arbitrary
`S₀` does not suffice: restriction to one base need not reflect
invertibility. -/
@[blueprint "alg_space_cotangent_base_change_model_bridge"]
theorem algSpaceCotangentBaseChange_isIso_of_model_isIso
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    (hcart : IsPullback pr1.hom gZ.hom d.hom q.hom)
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
    ∀ (hmodelAll : ∀ {S₀ : Scheme.{u}} {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
      (hU0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj))
      (hV0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj))
      (hZ0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ Z₀.obj))
      (hV'0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj))
      {AU AV AV' : Scheme.{u}}
      (aU : yoneda.obj AU ⟶ U₀.obj) (haU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aU)
      (hAU : B.Contains AU) (hAU0 : B.Contains (AU ⨯ S₀))
      (aV : yoneda.obj AV ⟶ V₀.obj) (haV : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV)
      (hAV : B.Contains AV) (hAV0 : B.Contains (AV ⨯ S₀))
      (aV' : yoneda.obj AV' ⟶ V'₀.obj) (haV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV')
      (hAV' : B.Contains AV') (hAV'0 : B.Contains (AV' ⨯ S₀))
      {PU PV' : Scheme.{u}}
      (aPU : yoneda.obj PU ⟶ pullback d.hom aV)
      (haPU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPU)
      (hPU : B.Contains PU) (hPU0 : B.Contains (PU ⨯ S₀))
      (aPV' : yoneda.obj PV' ⟶ pullback q.hom aV)
      (haPV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aPV')
      (hPV' : B.Contains PV') (hPV'0 : B.Contains (PV' ⨯ S₀)),
      IsIso (@Stacks.AlgebraicGeometry.Space.modelCotangentBaseChangeMap B S₀ hS₀
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj, hU0m⟩
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj, hV'0m⟩
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj, hV0m⟩
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ Z₀.obj, hZ0m⟩
        (ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft d.hom))
        (ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft q.hom))
        (ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft pr1.hom))
        (ObjectProperty.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft gZ.hom))
        (by
          apply ObjectProperty.hom_ext
          show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft pr1.hom ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft d.hom =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft gZ.hom ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op.whiskerLeft q.hom
          rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
          exact congrArg _ (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw))))
      (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso (ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ
    hmodelAll δ₁ hδ₁
  have hstalk := algSpaceCotangentBaseChange_stalkQuasiIso_of_model_isIso d gZ pr1 q hw hcart
    hmodelAll δ₁ hδ₁
  rw [ringedToposCotangentBaseChange_def]
  let base := Sheaf.RingedToposMorphism.squareBaseRingMap rd rgZ rq rpr1 δ₁
  refine (isIso_ringedToposCotangentMap_of_quasiIso rd.structureMap rgZ.structureMap rpr1
    base.1 base.2 ?_).2.2
  refine quasiIso_chain_of_transferMap rd.structureMap rgZ.structureMap rpr1 base.1 base.2 ?_
  let P : ObjectProperty (GrothendieckTopology.Point.{u + 1}
      (etaleTopology (ofAlgSpace Z₀).toSchPseudofunctor)) :=
    fun p => ∃ x : GeometricPoint (ofAlgSpace Z₀),
      Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)
  have hfam : (ObjectProperty.ofObj (fun i : {p // P p} => i.1)).IsConservativeFamilyOfPoints := by
    have h2 : ObjectProperty.ofObj (fun i : {p // P p} => i.1) = P := by
      funext p
      apply propext
      rw [ObjectProperty.ofObj_iff]
      constructor
      · rintro ⟨i, rfl⟩
        exact i.2
      · intro h
        exact ⟨⟨p, h⟩, rfl⟩
    rw [h2]
    exact geometricPoints_conservative (X := ofAlgSpace Z₀)
  exact Stacks.quasiIso_of_forall_sheafModuleFiberOfCommRing
    (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor) (fun i : {p // P p} => i.1) hfam _
    (fun i => hstalk i.1 i.2)

end HodgeAtoms.Stack
