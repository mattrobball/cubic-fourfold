module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.slice_chart_geometric_morphism
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.slice_chart_geometric_morphism

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The inverse image of `sliceChartGeometricMorphism` is restriction of sheaves of
sets along the slice chart functor. -/
theorem sliceChartGeometricMorphism_L {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    letI := sliceChartDense hX U
    (sliceChartGeometricMorphism hX U).L =
      (sliceChartFunctor hX U).sheafPushforwardContinuous (Type (u + 1))
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
        ((etaleTopology X.toSchPseudofunctor).over U) := by
  letI := sliceChartDense hX U
  rfl

/-- The geometric part of `sliceChartRingedMorphism` is
`sliceChartGeometricMorphism`. -/
theorem sliceChartRingedMorphism_geometric {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (sliceChartRingedMorphism hX U).geometric = sliceChartGeometricMorphism hX U := by
  simp only [sliceChartRingedMorphism]

/-- The structure map of `sliceChartRingedMorphism` is the canonical
structure-sheaf isomorphism `normalChartSliceStructureIso`, preceded by the
identification of the ringed inverse image with restriction along the slice chart
functor (stated with `HEq` because the two sides are typed over the geometric part
and its unfolding respectively). -/
theorem sliceChartRingedMorphism_structureMap_heq {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    letI := sliceChartDense hX U
    HEq (sliceChartRingedMorphism hX U).structureMap
      ((sliceChartRingedInverseIso hX U).hom ≫
        (normalChartSliceStructureIso hX U).hom) := by
  letI := sliceChartDense hX U
  simp only [sliceChartRingedMorphism]
  exact HEq.rfl

/-- The structure map of `sliceChartRingedMorphism` is an isomorphism. -/
theorem sliceChartRingedMorphism_structureMap_isIso {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    IsIso (sliceChartRingedMorphism hX U).structureMap := by
  letI := sliceChartDense hX U
  have h : (sliceChartRingedMorphism hX U).structureMap =
      (sliceChartRingedInverseIso hX U).hom ≫
        (normalChartSliceStructureIso hX U).hom := by
    simp only [sliceChartRingedMorphism]
  rw [h]
  refine ⟨⟨(normalChartSliceStructureIso hX U).inv ≫
    (sliceChartRingedInverseIso hX U).inv, ?_, ?_⟩⟩
  · calc ((sliceChartRingedInverseIso hX U).hom ≫
        (normalChartSliceStructureIso hX U).hom) ≫
        ((normalChartSliceStructureIso hX U).inv ≫
          (sliceChartRingedInverseIso hX U).inv)
        = (sliceChartRingedInverseIso hX U).hom ≫
            (sliceChartRingedInverseIso hX U).inv := by
          rw [Category.assoc,
            ← Category.assoc (normalChartSliceStructureIso hX U).hom
              (normalChartSliceStructureIso hX U).inv
              (sliceChartRingedInverseIso hX U).inv,
            Iso.hom_inv_id, Category.id_comp]
      _ = 𝟙 _ := Iso.hom_inv_id _
  · calc ((normalChartSliceStructureIso hX U).inv ≫
        (sliceChartRingedInverseIso hX U).inv) ≫
        ((sliceChartRingedInverseIso hX U).hom ≫
          (normalChartSliceStructureIso hX U).hom)
        = (normalChartSliceStructureIso hX U).inv ≫
            (normalChartSliceStructureIso hX U).hom := by
          rw [Category.assoc,
            ← Category.assoc (sliceChartRingedInverseIso hX U).inv
              (sliceChartRingedInverseIso hX U).hom
              (normalChartSliceStructureIso hX U).hom,
            Iso.inv_hom_id, Category.id_comp]
      _ = 𝟙 _ := Iso.inv_hom_id _

end HodgeAtoms.Stack
