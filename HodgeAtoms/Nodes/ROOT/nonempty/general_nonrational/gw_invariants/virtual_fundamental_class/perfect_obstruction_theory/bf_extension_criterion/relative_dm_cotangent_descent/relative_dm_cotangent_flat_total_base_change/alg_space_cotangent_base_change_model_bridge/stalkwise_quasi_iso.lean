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
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_fundamental_ring_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.stalk_transfer_of_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.model_stalk_equivs
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FlatEtaleLocalRing
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Over a terminal base scheme, every section of the restriction lies in the
`spaceRestriction` subfunctor, so the restricted presheaf is the whole restriction. -/
private theorem spaceRestriction_eq_top_of_isTerminal
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hterm : IsTerminal S) (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj S) :
    StacksBridge.spaceRestriction B S hS F q = ⊤ := by
  ext X x
  change x ∈ (StacksBridge.spaceRestriction B S hS F q).obj X ↔ True
  rw [StacksBridge.mem_spaceRestriction_iff]
  letI : Subsingleton
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop ⟶ S) :=
    ⟨fun a b => hterm.hom_ext a b⟩
  exact iff_of_true (Subsingleton.elim _ _) trivial

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Stalkwise form of the cotangent base-change bridge: under the hypotheses of
`alg_space_cotangent_base_change_model_bridge`, the project cotangent base-change map
(as a morphism of complexes of module sheaves on the small étale site of `Z₀`) is a
quasi-isomorphism on stalks at every geometric point of `Z₀`. -/
@[blueprint "alg_space_cotangent_base_change_stalkwise_quasi_iso"]
theorem algSpaceCotangentBaseChange_stalkQuasiIso_of_model_isIso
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
      let base := Sheaf.RingedToposMorphism.squareBaseRingMap rd rgZ rq rpr1 δ₁
      ∀ p : GrothendieckTopology.Point.{u + 1}
          (etaleTopology (ofAlgSpace Z₀).toSchPseudofunctor),
        (∃ x : GeometricPoint (ofAlgSpace Z₀),
          Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) →
        QuasiIso (((Stacks.sheafModuleFiberOfCommRing p
          (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (cotangentTransferComplexMap rd.structureMap rgZ.structureMap rpr1 base.1 base.2)) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ
    hmodelAll δ₁ hδ₁ base p ⟨x, ⟨e⟩⟩
  classical
  let S₀ : Scheme.{u} := Spec (.of (ULift.{u} ℤ))
  let hterm : IsTerminal S₀ := AlgebraicGeometry.specULiftZIsTerminal
  let qToTerm (F : SchemePresheaf.{u}) : F ⟶ yoneda.obj S₀ :=
    { app := fun T => TypeCat.ofHom fun (_ : F.obj T) => hterm.from T.unop
      naturality := by
        intro X Y f
        ext x
        exact hterm.hom_ext _ _ }
  obtain ⟨AU, aU, haU⟩ := U₀.property.exists_etaleAtlas
  obtain ⟨AV, aV, haV⟩ := V₀.property.exists_etaleAtlas
  obtain ⟨AZ, aZ, haZ⟩ := Z₀.property.exists_etaleAtlas
  obtain ⟨AV', aV', haV'⟩ := V'₀.property.exists_etaleAtlas
  obtain ⟨PU, aPU, haPU⟩ :=
    exists_etaleAtlas_pullback d.hom aV U₀.property.exists_etaleAtlas
      ⟨AV, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩
      V₀.property.representableDiagonal
  obtain ⟨PV', aPV', haPV'⟩ :=
    exists_etaleAtlas_pullback q.hom aV V'₀.property.exists_etaleAtlas
      ⟨AV, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩
      V₀.property.representableDiagonal
  let requiredList : List Scheme.{u} :=
    [S₀, AU, AU ⨯ S₀, AV, AV ⨯ S₀, AZ, AZ ⨯ S₀, AV', AV' ⨯ S₀,
      PU, PU ⨯ S₀, PV', PV' ⨯ S₀, Spec (CommRingCat.of x.K)]
  let required : Set Scheme.{u} := requiredList.toFinset
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing required
  have hS₀ : B.Contains S₀ := hB S₀ (by simp [required, requiredList])
  have hAU : B.Contains AU := hB AU (by simp [required, requiredList])
  have hAU₀ : B.Contains (AU ⨯ S₀) := hB (AU ⨯ S₀) (by simp [required, requiredList])
  have hAV : B.Contains AV := hB AV (by simp [required, requiredList])
  have hAV₀ : B.Contains (AV ⨯ S₀) := hB (AV ⨯ S₀) (by simp [required, requiredList])
  have hAZ : B.Contains AZ := hB AZ (by simp [required, requiredList])
  have hAV' : B.Contains AV' := hB AV' (by simp [required, requiredList])
  have hAV'₀ : B.Contains (AV' ⨯ S₀) := hB (AV' ⨯ S₀) (by simp [required, requiredList])
  have hPU : B.Contains PU := hB PU (by simp [required, requiredList])
  have hPU₀ : B.Contains (PU ⨯ S₀) := hB (PU ⨯ S₀) (by simp [required, requiredList])
  have hPV' : B.Contains PV' := hB PV' (by simp [required, requiredList])
  have hPV'₀ : B.Contains (PV' ⨯ S₀) := hB (PV' ⨯ S₀) (by simp [required, requiredList])
  let resU := StacksBridge.spaceRestriction B S₀ hS₀ U₀.obj (qToTerm U₀.obj)
  let resV := StacksBridge.spaceRestriction B S₀ hS₀ V₀.obj (qToTerm V₀.obj)
  let resZ := StacksBridge.spaceRestriction B S₀ hS₀ Z₀.obj (qToTerm Z₀.obj)
  let resV' := StacksBridge.spaceRestriction B S₀ hS₀ V'₀.obj (qToTerm V'₀.obj)
  have hresU : resU = ⊤ := spaceRestriction_eq_top_of_isTerminal
    B S₀ hS₀ hterm U₀.obj (qToTerm U₀.obj)
  have hresV : resV = ⊤ := spaceRestriction_eq_top_of_isTerminal
    B S₀ hS₀ hterm V₀.obj (qToTerm V₀.obj)
  have hresZ : resZ = ⊤ := spaceRestriction_eq_top_of_isTerminal
    B S₀ hS₀ hterm Z₀.obj (qToTerm Z₀.obj)
  have hresV' : resV' = ⊤ := spaceRestriction_eq_top_of_isTerminal
    B S₀ hS₀ hterm V'₀.obj (qToTerm V'₀.obj)
  have hU0res := StacksBridge.isAlgebraicSpace_spaceRestriction B S₀ hS₀ U₀.obj
    U₀.property (qToTerm U₀.obj) ⟨AU, aU, haU⟩ hAU
  have hV0res := StacksBridge.isAlgebraicSpace_spaceRestriction B S₀ hS₀ V₀.obj
    V₀.property (qToTerm V₀.obj) ⟨AV, aV, haV⟩ hAV
  have hZ0res := StacksBridge.isAlgebraicSpace_spaceRestriction B S₀ hS₀ Z₀.obj
    Z₀.property (qToTerm Z₀.obj) ⟨AZ, aZ, haZ⟩ hAZ
  have hV'0res := StacksBridge.isAlgebraicSpace_spaceRestriction B S₀ hS₀ V'₀.obj
    V'₀.property (qToTerm V'₀.obj) ⟨AV', aV', haV'⟩ hAV'
  have hU0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ U₀.obj) := by
    letI : IsIso resU.ι := (CategoryTheory.Subfunctor.eq_top_iff_isIso resU).mp hresU
    exact Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B S₀ hS₀ (asIso resU.ι).symm hU0res
  have hV0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V₀.obj) := by
    letI : IsIso resV.ι := (CategoryTheory.Subfunctor.eq_top_iff_isIso resV).mp hresV
    exact Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B S₀ hS₀ (asIso resV.ι).symm hV0res
  have hZ0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ Z₀.obj) := by
    letI : IsIso resZ.ι := (CategoryTheory.Subfunctor.eq_top_iff_isIso resZ).mp hresZ
    exact Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B S₀ hS₀ (asIso resZ.ι).symm hZ0res
  have hV'0m : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op ⋙ V'₀.obj) := by
    letI : IsIso resV'.ι := (CategoryTheory.Subfunctor.eq_top_iff_isIso resV').mp hresV'
    exact Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B S₀ hS₀ (asIso resV'.ι).symm hV'0res
  have hmodel := hmodelAll hU0m hV0m hZ0m hV'0m
    aU haU hAU hAU₀ aV haV hAV hAV₀ aV' haV' hAV' hAV'₀
    aPU haPU hPU hPU₀ aPV' haPV' hPV' hPV'₀
  have hBK : B.Contains (Spec (CommRingCat.of x.K)) :=
    hB _ (by simp [required, requiredList])
  let w := modelGeomPoint (hS0 := hS₀) hterm x hBK
  let R := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S₀ hS₀).op
  let wU := Stacks.AlgebraicGeometry.Space.geometricPointMap (R.whiskerLeft pr1.hom) w
  let wV' := Stacks.AlgebraicGeometry.Space.geometricPointMap (R.whiskerLeft gZ.hom) w
  let wV := Stacks.AlgebraicGeometry.Space.geometricPointMap (R.whiskerLeft q.hom) wV'
  have hpt : wV = Stacks.AlgebraicGeometry.Space.geometricPointMap (R.whiskerLeft d.hom) wU := by
    have h : R.whiskerLeft gZ.hom ≫ R.whiskerLeft q.hom =
        R.whiskerLeft pr1.hom ≫ R.whiskerLeft d.hom := by
      rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
      exact congrArg _ (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw.symm)
    exact congrArg (fun k => Stacks.AlgebraicGeometry.Space.geometricPointMap k w) h
  have hqi := quasiIso_etaleLocalRing_fundamentalComplexMap_of_isIso_modelCotangentBaseChangeMap
    _ hmodel w
  obtain ⟨qU, eU, α, β, hα, hβ, hsq, ρR, ρA, ρB, ρC, hRA, hRB, hAC, hBC⟩ :=
    exists_modelStalkEquivs d gZ pr1 q hw hterm hU0m hV0m hZ0m hV'0m aU haU hAU aV haV hAV
      aZ haZ hAZ aV' haV' hAV' p x e hBK δ₁ hδ₁ hpt
  let Rw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (R ⋙ V₀.obj) wV
  let Aw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (R ⋙ V'₀.obj) wV'
  let Bw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (R ⋙ U₀.obj) wU
  let Cw := Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (R ⋙ Z₀.obj) w
  letI : Algebra Rw Aw := (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hV'0m
    (R.whiskerLeft q.hom) wV').toAlgebra
  letI : Algebra Rw Bw := ((eqToHom (C := CommRingCat.{u + 1})
      (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (R ⋙ V₀.obj)) hpt) ≫
    CommRingCat.ofHom (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hU0m
      (R.whiskerLeft d.hom) wU)).hom).toAlgebra
  letI : Algebra Aw Cw := (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hZ0m
    (R.whiskerLeft gZ.hom) w).toAlgebra
  letI : Algebra Bw Cw := (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hZ0m
    (R.whiskerLeft pr1.hom) w).toAlgebra
  letI : Algebra Rw Cw := ((Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hZ0m
      (R.whiskerLeft gZ.hom) w).comp (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hV'0m
      (R.whiskerLeft q.hom) wV')).toAlgebra
  haveI : IsScalarTower Rw Aw Cw := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Rw Bw Cw := IsScalarTower.of_algebraMap_eq fun r => ρC.injective <|
    ((hAC _).trans (congrArg _ (hRA r))).trans
      ((DFunLike.congr_fun hsq (ρR r)).trans ((congrArg β (hRB r).symm).trans (hBC _).symm))
  exact quasiIso_stalk_transferMap_of_ringModel rd.structureMap rgZ.structureMap rpr1
    base.1 base.2 p qU eU α β hα hβ hsq (R₁ := Rw) (A₁ := Aw) (B₁ := Bw) (C₁ := Cw)
    ρR ρA ρB ρC hRA hRB hAC hBC hqi

end HodgeAtoms.Stack
