module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.chart_induced_restriction

import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

set_option backward.isDefEq.respectTransparency false in
/-- Construct the comparison whose mate is restriction along each section pair.
This same comparison transports the structure map of the induced étale morphism. -/
@[blueprint "stack_projective_bundle_etale_chart_slice_transport_underlying"]
theorem chartEtaleSliceTransportUnderlying {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let J := etaleTopology Y.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T)
    ∀ (hDense : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z)),
    letI := hDense
    let F := (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    ∀ (rEt : Sheaf.RingedToposMorphism R (R.over Z))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) Z)
      (hStructure :
        (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
          (sheafCompose (J.over Z) (forget CommRingCat.{u + 1})).map rEt.structureMap =
        eEt.hom.app ((sheafCompose J (forget CommRingCat.{u + 1})).obj R)),
    let gA : GeometricMorphism (J.over Z) K :=
      { L := F.asEquivalence.functor, R := F.asEquivalence.inverse,
        adj := F.asEquivalence.toAdjunction }
    ∀ (sA : (Sheaf.ringedInverseImage gA).obj (R.over Z) ≅
        ((sliceChartFunctor hY Z).sheafPushforwardContinuous
          CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z))
      (hsA : ∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage gA).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget CommRingCat.{u + 1})).map sA.hom).hom.app V y = y)
      (hsAinv : ∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget CommRingCat.{u + 1})).obj
          (((sliceChartFunctor hY Z).sheafPushforwardContinuous
            CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget CommRingCat.{u + 1})).map sA.inv).hom.app V y = y)
      (hsAring : ∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage gA).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.hom).hom.app V y = y)
      (hsAinvRing : ∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj
          (((sliceChartFunctor hY Z).sheafPushforwardContinuous
            CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.inv).hom.app V y = y),
      ∃ e : η.geometric.L ≅ rEt.geometric.L ⋙ F,
      (∀ (M : Sheaf J (Type (u + 1)))
        (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (a : M.obj.obj (op V))
        (s : ((sectionPairFunctor x hY (schemeStack_isDeligneMumford T)).obj V).obj.obj (op W)),
        let α := e.hom.app M ≫ F.map (eEt.hom.app M)
        let mate := η.geometric.adj.homEquiv M _ α
        (mate.hom.app (op V) a).hom.app (op W) s =
          M.obj.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op a) ∧
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
          η.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map η.structureMap =
        e.hom.app ((sheafCompose J (forget CommRingCat.{u + 1})).obj R) ≫
          F.map
            ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
                rEt.geometric).hom.app R ≫
              (sheafCompose (J.over Z) (forget CommRingCat.{u + 1})).map
                rEt.structureMap) ≫
          (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            gA).hom.app (R.over Z) ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map
            (sA.hom ≫ (normalChartSliceStructureIso hY Z).hom) := by
  intro Z J K R S η hDense F rEt eEt hStructure gA sA hsA hsAinv hsAring hsAinvRing
  obtain ⟨e₀, hSections, hRing⟩ := chartInducedRestriction hY Z hDense
  let e : η.geometric.L ≅ rEt.geometric.L ⋙ F := e₀ ≪≫ Functor.isoWhiskerRight eEt.symm F
  have hα (M : Sheaf J (Type (u + 1))) :
      e.hom.app M ≫ F.map (eEt.hom.app M) = e₀.hom.app M := by
    change (e₀.hom.app M ≫ F.map (eEt.inv.app M)) ≫ F.map (eEt.hom.app M) = _
    rw [Category.assoc, ← F.map_comp, eEt.inv_hom_id_app, F.map_id]
    exact Category.comp_id _
  refine ⟨e, ?_, ?_⟩
  · intro M V W a s
    dsimp only
    rw [hα]
    exact hSections M V W a s
  · rw [hStructure, ← Category.assoc, hα]
    refine hRing.trans ?_
    congr 1
    rw [Functor.map_comp, ← Category.assoc]
    have hs :
        (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification gA).hom.app (R.over Z) ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map sA.hom =
        𝟙 (F.obj ((sheafCompose (J.over Z) (forget CommRingCat.{u + 1})).obj (R.over Z))) := by
      ext W y
      exact hsA W y
    rw [hs, Category.id_comp]

end HodgeAtoms.Stack
