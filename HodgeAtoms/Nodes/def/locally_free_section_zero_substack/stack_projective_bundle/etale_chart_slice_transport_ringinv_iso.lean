module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the restricted structure sheaf along the geometric
morphism of the equivalent slice-chart functor is the pushforward of the
restricted structure sheaf of commutative rings along the slice-chart functor,
sectionwise by the identity. -/
@[blueprint "stack_projective_bundle_etale_chart_slice_transport_ringinv_iso"]
theorem chartEtaleSliceTransportRingInvIso {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let J := etaleTopology Y.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let R := structureSheafCommRing Y.toSchPseudofunctor
    ∀ (hDense : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z)),
    letI := hDense
    let F := (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    let gA : GeometricMorphism (J.over Z) K :=
      { L := F.asEquivalence.functor, R := F.asEquivalence.inverse,
        adj := F.asEquivalence.toAdjunction }
    ∃ (sA : (Sheaf.ringedInverseImage gA).obj (R.over Z) ≅
        ((sliceChartFunctor hY Z).sheafPushforwardContinuous
          CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z)),
      (∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage gA).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget CommRingCat.{u + 1})).map sA.hom).hom.app V y = y) ∧
      (∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget CommRingCat.{u + 1})).obj
          (((sliceChartFunctor hY Z).sheafPushforwardContinuous
            CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget CommRingCat.{u + 1})).map sA.inv).hom.app V y = y) ∧
      (∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage gA).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.hom).hom.app V y = y) ∧
      (∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj
          (((sliceChartFunctor hY Z).sheafPushforwardContinuous
            CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.inv).hom.app V y = y) := by
  intro Z J K R hDense F gA
  letI : @BraidedCategory (Sheaf (J.over Z) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits gA.L := gA.preservesFiniteLimits
  letI : gA.L.Braided := Functor.Braided.ofChosenFiniteProducts gA.L
  have hμ (X Z' : Sheaf (J.over Z) (Type (u + 1))) :
      Functor.LaxMonoidal.μ gA.L X Z' = 𝟙 (gA.L.obj X ⊗ gA.L.obj Z') := by
    refine CartesianMonoidalCategory.hom_ext (X := gA.L.obj X) (Y := gA.L.obj Z')
      (Functor.LaxMonoidal.μ gA.L X Z') (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst gA.L X Z').trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd gA.L X Z').trans (Category.id_comp _).symm
  let A := (Sheaf.sheafCommRingEquivCommRingObj (J.over Z)).functor.obj (R.over Z)
  letI : CommRingObj A.X := A.commRingObj
  let B := (Sheaf.ringedInverseImage gA).obj (R.over Z)
  let sA : B ≅ ((sliceChartFunctor hY Z).sheafPushforwardContinuous
      CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z) :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun V =>
      RingEquiv.toCommRingCatIso (R := B.obj.obj V)
        (S := (((sliceChartFunctor hY Z).sheafPushforwardContinuous
          CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z)).obj.obj V)
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := by
            intro a b
            change (Functor.LaxMonoidal.μ gA.L A.X A.X ≫
              gA.L.map (MonObj.mul (X := A.X))).hom.app V (a, b) = _
            rw [hμ]
            rfl
          map_add' := by
            intro a b
            change (Functor.LaxMonoidal.μ gA.L A.X A.X ≫
              gA.L.map (AddMonObj.add (X := A.X))).hom.app V (a, b) = _
            rw [hμ]
            rfl })
      (by intro V W f; ext x; rfl))
  exact ⟨sA, fun V y => rfl, fun V y => rfl, fun V y => rfl, fun V y => rfl⟩

end HodgeAtoms.Stack
