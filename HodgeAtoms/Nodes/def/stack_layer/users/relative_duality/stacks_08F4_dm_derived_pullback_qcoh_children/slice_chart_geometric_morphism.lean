module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Restriction of sheaves of sets along `sliceChartFunctor` is an equivalence,
because that functor is a dense subsite. -/
theorem sliceChartSheafRestriction_isEquivalence
    {X : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    letI := sliceChartDense hX U
    ((sliceChartFunctor hX U).sheafPushforwardContinuous (Type (u + 1))
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
      ((etaleTopology X.toSchPseudofunctor).over U)).IsEquivalence := by
  letI := sliceChartDense hX U
  infer_instance

/-- Geometric morphism from the small étale topos of the chart algebraic space `U.V`
to the slice of the étale topos of `X` over `U`. Its inverse image is restriction
along `sliceChartFunctor hX U`. -/
@[blueprint "stacks_08F4_slice_chart_geometric_morphism"]
def sliceChartGeometricMorphism
    {X : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    GeometricMorphism
      ((etaleTopology X.toSchPseudofunctor).over U)
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor) :=
  letI := sliceChartDense hX U
  let L := (sliceChartFunctor hX U).sheafPushforwardContinuous (Type (u + 1))
    (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
    ((etaleTopology X.toSchPseudofunctor).over U)
  letI : L.IsEquivalence := sliceChartSheafRestriction_isEquivalence hX U
  { L := L
    R := L.inv
    adj := L.asEquivalence.toAdjunction }

noncomputable def sliceChartRingedInverseIso {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    letI := sliceChartDense hX U
    (Sheaf.ringedInverseImage (sliceChartGeometricMorphism hX U)).obj
        ((structureSheafCommRing X.toSchPseudofunctor).over U) ≅
      ((sliceChartFunctor hX U).sheafPushforwardContinuous CommRingCat.{u + 1}
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
        ((etaleTopology X.toSchPseudofunctor).over U)).obj
        ((structureSheafCommRing X.toSchPseudofunctor).over U) := by
  let F := sliceChartFunctor hX U
  let J := (etaleTopology X.toSchPseudofunctor).over U
  let K := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
  letI := sliceChartDense hX U
  let L := F.sheafPushforwardContinuous (Type (u + 1)) K J
  letI : L.IsEquivalence := sliceChartSheafRestriction_isEquivalence hX U
  let _ : MonoidalCategory (Sheaf J (Type (u + 1))) :=
    SemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Sheaf K (Type (u + 1))) :=
    SemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : @BraidedCategory (Sheaf J (Type (u + 1))) _
      SemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : @BraidedCategory (Sheaf K (Type (u + 1))) _
      SemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Limits.PreservesFiniteLimits L :=
    (sliceChartGeometricMorphism hX U).preservesFiniteLimits
  let _ : L.Braided := Functor.Braided.ofChosenFiniteProducts L
  have hμ : ∀ (Y Z : Sheaf J (Type (u + 1))) (W : (AlgebraicSpaceEtaleObject
        (ofAlgSpace U.V).toSchPseudofunctor)ᵒᵖ)
      (x : Y.obj.obj (F.op.obj W)) (y : Z.obj.obj (F.op.obj W)),
      (Functor.LaxMonoidal.μ L Y Z).hom.app W (x, y) = (x, y) := by
    intro Y Z W x y
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst L Y Z)) W) (x, y)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd L Y Z)) W) (x, y)
    exact Prod.ext h₁ h₂
  let A := (structureSheafCommRing X.toSchPseudofunctor).over U
  let RA := (Sheaf.sheafCommRingEquivCommRingObj J).functor.obj A
  letI : CommRingObj RA.X := RA.commRingObj
  letI : MonObj (L.obj RA.X) := L.monObjObj RA.X
  letI : AddGrpObj (L.obj RA.X) := L.addGrpObjObj
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun W =>
    RingEquiv.toCommRingCatIso
      (R := ((Sheaf.ringedInverseImage (sliceChartGeometricMorphism hX U)).obj A).obj.obj W)
      (S := ((F.sheafPushforwardContinuous CommRingCat.{u + 1} K J).obj A).obj.obj W)
      { Equiv.refl _ with
        map_mul' := fun x y => by
          exact congrArg (fun p => ConcreteCategory.hom
            ((MonObj.mul (X := RA.X)).hom.app (F.op.obj W)) p) (hμ RA.X RA.X W x y)
        map_add' := fun x y => by
          exact congrArg (fun p => ConcreteCategory.hom
            ((AddMonObj.add (X := RA.X)).hom.app (F.op.obj W)) p) (hμ RA.X RA.X W x y) }) ?_)
  intro W1 W2 f
  ext x
  rfl

/-- Ringed-topos morphism from the small étale topos of the chart algebraic space
`U.V` to the slice over `U`: its geometric part is `sliceChartGeometricMorphism`,
and its structure map is the canonical structure-sheaf isomorphism
`normalChartSliceStructureIso`, transported along the identification of the ringed
inverse image with restriction along `sliceChartFunctor`. -/
@[blueprint "stacks_08F4_slice_chart_ringed_morphism"]
def sliceChartRingedMorphism {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Sheaf.RingedToposMorphism ((structureSheafCommRing X.toSchPseudofunctor).over U)
      (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor) where
  geometric := sliceChartGeometricMorphism hX U
  structureMap := by
    letI := sliceChartDense hX U
    exact (sliceChartRingedInverseIso hX U).hom ≫ (normalChartSliceStructureIso hX U).hom

/-- Restriction along the chart functor identifies the underlying inverse image
and takes the structure morphism to the canonical chart isomorphism. -/
@[blueprint "slice_chart_ringed_restriction"]
theorem sliceChartRingedRestriction {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    letI := sliceChartDense hX U
    let J := (etaleTopology X.toSchPseudofunctor).over U
    let K := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
    let A := (structureSheafCommRing X.toSchPseudofunctor).over U
    let f := sliceChartRingedMorphism hX U
    ∃ e : f.geometric.L ≅ (sliceChartFunctor hX U).sheafPushforwardContinuous (Type (u + 1)) K J,
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app A ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map f.structureMap =
        e.hom.app ((sheafCompose J (forget CommRingCat.{u + 1})).obj A) ≫
          (sheafCompose K (forget CommRingCat.{u + 1})).map
            (normalChartSliceStructureIso hX U).hom := by
  intro J K A f
  letI := sliceChartDense hX U
  letI : @BraidedCategory (Sheaf J (Type (u + 1))) _
      SemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type (u + 1))) _
      SemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  refine ⟨Iso.refl _, ?_⟩
  rw [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id]
  ext W y
  rfl

end HodgeAtoms.Stack
