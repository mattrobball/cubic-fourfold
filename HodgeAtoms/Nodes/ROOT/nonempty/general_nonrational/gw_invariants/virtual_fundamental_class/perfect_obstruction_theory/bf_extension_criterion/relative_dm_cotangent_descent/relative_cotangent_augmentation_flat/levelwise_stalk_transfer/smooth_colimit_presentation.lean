module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_affine_filtered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_affine_final
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_colimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_filtered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

/-- If every level source augmentation of the relative Čech presentation is representable
and smooth, then at every point of the total small étale site the stalk map of the
structure map of the ringed augmentation is, as an arrow of commutative rings, isomorphic
to the filtered colimit map of smooth ring homomorphisms.  The indexing category is the
category of affine chart-lifts, which is filtered and cofinal among all chart-lifts.
Stacks Project Lemmas 67.37.7 (Tag 04TA), 85.3.5 (Tag 09WG), and 85.4.2 (Tag 0D70) supply
the cited flatness, level, and augmentation statements. -/
@[blueprint "relative_cotangent_augmentation_stalk_smooth_colimit"]
theorem relativeCotangentAugmentation_stalkMap_smoothColimit
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (hLevel : ∀ n : SemiSimplexCategoryᵒᵖ,
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (relativeCechSourceAugmentation hS f hf a n))
    (p : GrothendieckTopology.Point.{u + 1}
      (SimplicialSpaceEtaleSite.topology
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∃ (K : Type (u + 1)) (_ : SmallCategory K) (_ : IsFiltered K)
      (A B : K ⥤ CommRingCat.{u + 1}) (φ : A ⟶ B),
      (∀ k, RingHom.Smooth (φ.app k).hom) ∧
        Nonempty (Arrow.mk ((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (relativeCotangentAugmentation hS f hf a hX).structureMap) ≅ Arrow.mk (colimMap φ)) := by
  classical
  have : IsFiltered (ObjectProperty.FullSubcategory
      (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k)) :=
    chartLiftAffineIsFiltered hS f hf a hX p
  have : Functor.Final (ObjectProperty.ι
      (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k)) :=
    chartLiftAffineFinal hS f hf a p
  obtain ⟨eA, eB, w⟩ := chartLiftColimit hS f hf a hX p
  set iA := Functor.Final.colimitIso (ObjectProperty.ι
      (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
    (chartLiftSourceDiagram hS f hf a p) with hiA
  set iB := Functor.Final.colimitIso (ObjectProperty.ι
      (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
    (chartLiftTargetDiagram hS f hf a p) with hiB
  set eA' := iA ≪≫ eA with heA'
  set eB' := iB ≪≫ eB with heB'
  have hw' : eA'.hom ≫ ((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (relativeCotangentAugmentation hS f hf a hX).structureMap) =
      colimMap (Functor.whiskerLeft (ObjectProperty.ι
        (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
        (chartLiftMap hS f hf a p)) ≫ eB'.hom := by
    apply Limits.colimit.hom_ext
    intro k
    simp only [heA', heB', hiA, hiB, Iso.trans_hom, Category.assoc,
      Functor.Final.ι_colimitIso_hom_assoc, Limits.ι_colimMap_assoc,
      Functor.whiskerLeft_app]
    rw [w]
    simp only [← Category.assoc, Limits.ι_colimMap]
  refine ⟨ObjectProperty.FullSubcategory
      (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k), inferInstance,
    inferInstance,
    ObjectProperty.ι _ ⋙ chartLiftSourceDiagram hS f hf a p,
    ObjectProperty.ι _ ⋙ chartLiftTargetDiagram hS f hf a p,
    Functor.whiskerLeft _ (chartLiftMap hS f hf a p), ?_, ?_⟩
  · intro k
    exact chartLiftSmooth hS f hf a p k.obj k.property
  · have w'' : eA'.inv ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι
          (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
          (chartLiftMap hS f hf a p)) =
        ((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (relativeCotangentAugmentation hS f hf a hX).structureMap) ≫ eB'.inv := by
      have w₁ : (eA'.inv ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι
            (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
            (chartLiftMap hS f hf a p))) ≫ eB'.hom =
          ((p.sheafFiber (A := CommRingCat.{u + 1})).map
            (relativeCotangentAugmentation hS f hf a hX).structureMap) := by
        calc (eA'.inv ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι
                (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
                (chartLiftMap hS f hf a p))) ≫ eB'.hom
            = eA'.inv ≫ (colimMap (Functor.whiskerLeft (ObjectProperty.ι
                (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
                (chartLiftMap hS f hf a p)) ≫ eB'.hom) := by
              rw [Category.assoc]
          _ = eA'.inv ≫ (eA'.hom ≫ ((p.sheafFiber (A := CommRingCat.{u + 1})).map
                (relativeCotangentAugmentation hS f hf a hX).structureMap)) := by
              rw [← hw']
          _ = (eA'.inv ≫ eA'.hom) ≫ ((p.sheafFiber (A := CommRingCat.{u + 1})).map
                (relativeCotangentAugmentation hS f hf a hX).structureMap) := by
              rw [← Category.assoc]
          _ = ((p.sheafFiber (A := CommRingCat.{u + 1})).map
                (relativeCotangentAugmentation hS f hf a hX).structureMap) := by
              rw [Iso.inv_hom_id, Category.id_comp]
      calc eA'.inv ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι
              (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
              (chartLiftMap hS f hf a p))
          = (eA'.inv ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι
              (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
              (chartLiftMap hS f hf a p))) ≫ 𝟙 _ := by rw [Category.comp_id]
        _ = (eA'.inv ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι
              (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
              (chartLiftMap hS f hf a p))) ≫ (eB'.hom ≫ eB'.inv) := by
              rw [Iso.hom_inv_id]
        _ = ((eA'.inv ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι
              (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k))
              (chartLiftMap hS f hf a p))) ≫ eB'.hom) ≫ eB'.inv := by
              rw [← Category.assoc]
        _ = ((p.sheafFiber (A := CommRingCat.{u + 1})).map
              (relativeCotangentAugmentation hS f hf a hX).structureMap) ≫ eB'.inv := by
              rw [w₁]
    exact ⟨Arrow.isoMk' _ _ eA'.symm eB'.symm w''⟩

end HodgeAtoms.Stack
