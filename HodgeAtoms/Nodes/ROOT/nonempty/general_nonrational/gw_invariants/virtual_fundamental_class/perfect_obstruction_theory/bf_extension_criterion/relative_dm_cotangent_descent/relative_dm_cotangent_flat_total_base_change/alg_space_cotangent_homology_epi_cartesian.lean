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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.stalk_transfer_of_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.model_stalk_equivs
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FlatEtaleLocalRing
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.fundamental_epi_of_weakly_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.epi_homology_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.epi_homology_of_stalks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingFibreProduct

/-!
# The cotangent base-change map of a cartesian square of algebraic spaces is onto in degree -1
-/

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- An algebraic space, restricted to a big fppf site over a terminal base scheme that contains an
étale atlas of it, is an algebraic space there. -/
private theorem isAlgebraicSpace_restriction_of_isTerminal
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hterm : IsTerminal S) (X : AlgSpace.{u}) {A : Scheme.{u}} (a : yoneda.obj A ⟶ X.obj)
    (ha : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a) (hA : B.Contains A) :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op ⋙ X.obj) := by
  let s : X.obj ⟶ yoneda.obj S :=
    { app := fun T => TypeCat.ofHom fun (_ : X.obj.obj T) => hterm.from T.unop
      naturality := by
        intro Y Z f
        ext x
        exact hterm.hom_ext _ _ }
  let r := StacksBridge.spaceRestriction B S hS X.obj s
  have hr : r = ⊤ := by
    ext Y x
    change x ∈ (StacksBridge.spaceRestriction B S hS X.obj s).obj Y ↔ True
    rw [StacksBridge.mem_spaceRestriction_iff]
    letI : Subsingleton
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop ⟶ S) :=
      ⟨fun a b => hterm.hom_ext a b⟩
    exact iff_of_true (Subsingleton.elim _ _) trivial
  have h := StacksBridge.isAlgebraicSpace_spaceRestriction B S hS X.obj X.property s ⟨A, a, ha⟩ hA
  letI : IsIso r.ι := (CategoryTheory.Subfunctor.eq_top_iff_isIso r).mp hr
  exact Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B S hS (asIso r.ι).symm h

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- For a cartesian square of algebraic spaces, with no flatness hypothesis, the map of complexes
underlying the cotangent base-change map is, on the stalk at every geometric point, an epimorphism
on homology in each degree at least `-1`. -/
private theorem algSpaceCotangentBaseChange_stalk_homology_epi_of_cartesian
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
    ∀ (n : ℤ) (_ : -1 ≤ n)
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
        Epi (HomologicalComplex.homologyMap (((Stacks.sheafModuleFiberOfCommRing p
          (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (cotangentTransferComplexMap rd.structureMap rgZ.structureMap rpr1 base.1 base.2)) n) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ
    n hn δ₁ hδ₁ base p ⟨x, ⟨e⟩⟩
  classical
  let S₀ : Scheme.{u} := Spec (.of (ULift.{u} ℤ))
  let hterm : IsTerminal S₀ := AlgebraicGeometry.specULiftZIsTerminal
  obtain ⟨AU, aU, haU⟩ := U₀.property.exists_etaleAtlas
  obtain ⟨AV, aV, haV⟩ := V₀.property.exists_etaleAtlas
  obtain ⟨AZ, aZ, haZ⟩ := Z₀.property.exists_etaleAtlas
  obtain ⟨AV', aV', haV'⟩ := V'₀.property.exists_etaleAtlas
  let requiredList : List Scheme.{u} :=
    [S₀, AU, AV, AZ, AV', Spec (CommRingCat.of x.K)]
  let required : Set Scheme.{u} := requiredList.toFinset
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing required
  have hS₀ : B.Contains S₀ := hB S₀ (by simp [required, requiredList])
  have hAU : B.Contains AU := hB AU (by simp [required, requiredList])
  have hAV : B.Contains AV := hB AV (by simp [required, requiredList])
  have hAZ : B.Contains AZ := hB AZ (by simp [required, requiredList])
  have hAV' : B.Contains AV' := hB AV' (by simp [required, requiredList])
  have hU0m := isAlgebraicSpace_restriction_of_isTerminal B S₀ hS₀ hterm U₀ aU haU hAU
  have hV0m := isAlgebraicSpace_restriction_of_isTerminal B S₀ hS₀ hterm V₀ aV haV hAV
  have hZ0m := isAlgebraicSpace_restriction_of_isTerminal B S₀ hS₀ hterm Z₀ aZ haZ hAZ
  have hV'0m := isAlgebraicSpace_restriction_of_isTerminal B S₀ hS₀ hterm V'₀ aV' haV' hAV'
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
  let mU : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨R ⋙ U₀.obj, hU0m⟩
  let mV : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨R ⋙ V₀.obj, hV0m⟩
  let mZ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨R ⋙ Z₀.obj, hZ0m⟩
  let mV' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S₀ hS₀ := ⟨R ⋙ V'₀.obj, hV'0m⟩
  let mq : mV' ⟶ mV := ObjectProperty.homMk (R.whiskerLeft q.hom)
  let md : mU ⟶ mV := ObjectProperty.homMk (R.whiskerLeft d.hom)
  let mg : mZ ⟶ mV' := ObjectProperty.homMk (R.whiskerLeft gZ.hom)
  let mp : mZ ⟶ mU := ObjectProperty.homMk (R.whiskerLeft pr1.hom)
  have hpresh : IsPullback mg.hom mp.hom mq.hom md.hom :=
    IsPullback.of_forall_isPullback_app (fun Y =>
      hcart.flip.map ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (R.obj Y)))
  have hpb : IsPullback mg mp mq md :=
    IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ hpresh.w) hpresh
  obtain ⟨ψ, hψA, hψB, hW⟩ :=
    Stacks.AlgebraicGeometry.Space.cartesian_etaleStalk_tensor_weaklyEtale B S₀ hS₀ mg mp mq md
      hpb w
  have hepi := epi_homologyMap_fundamentalComplexMap_of_weaklyEtale
    (R := Rw) (A := Aw) (B := Bw) (C := Cw) ψ hW
    (fun a => DFunLike.congr_fun hψA a) (fun b => DFunLike.congr_fun hψB b) n hn
  exact (stalk_transferMap_transport_of_ringModel rd.structureMap rgZ.structureMap rpr1
    base.1 base.2 p qU eU α β hα hβ hsq (R₁ := Rw) (A₁ := Aw) (B₁ := Bw) (C₁ := Cw)
    ρR ρA ρB ρC hRA hRB hAC hBC).2 n hepi

/-- For a cartesian square of algebraic spaces, with no flatness hypothesis, the small-étale
ringed-topos cotangent base-change map is an epimorphism on homology in each degree at least `-1`:
the defect of base change for the cotangent complex starts in degree `-2` (Stacks 09DM). -/
@[blueprint "alg_space_cotangent_homology_epi_cartesian"]
theorem algSpaceCotangentBaseChange_homology_epi_of_cartesian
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
    ∀ (n : ℤ) (_ : -1 ≤ n)
      (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      Epi ((DerivedCategory.homologyFunctor _ n).map
        (ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁)) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ n hn δ₁ hδ₁
  have hstalk := algSpaceCotangentBaseChange_stalk_homology_epi_of_cartesian d gZ pr1 q hw hcart
    n hn δ₁ hδ₁
  let base := Sheaf.RingedToposMorphism.squareBaseRingMap rd rgZ rq rpr1 δ₁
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
  have h1 := epi_homologyMap_of_forall_sheafModuleFiber
    (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor) (fun i : {p // P p} => i.1) hfam
    (cotangentTransferComplexMap rd.structureMap rgZ.structureMap rpr1 base.1 base.2) n
    (fun i => hstalk i.1 i.2)
  have h2 := (epi_homologyFunctor_map_Q_iff _ n).mpr h1
  have hiso := isIso_pullbackCochainComparison_cotangent rd.structureMap rpr1
  have hmap : ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁ = _ :=
    (ringedToposCotangentBaseChange_def rd rgZ rq rpr1 δ₁).trans
      (ringedToposCotangentMap_eq_transferMap rd.structureMap rgZ.structureMap rpr1
        base.1 base.2)
  have key : ∀ {K L N : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))} (f : K ⟶ L) (g : L ⟶ N),
      IsIso f → Epi ((DerivedCategory.homologyFunctor _ n).map g) →
        Epi ((DerivedCategory.homologyFunctor _ n).map (f ≫ g)) := by
    intro K L N f g hf hg
    rw [Functor.map_comp]
    exact epi_comp' inferInstance hg
  rw [hmap]
  exact key _ _ hiso h2

end HodgeAtoms.Stack
