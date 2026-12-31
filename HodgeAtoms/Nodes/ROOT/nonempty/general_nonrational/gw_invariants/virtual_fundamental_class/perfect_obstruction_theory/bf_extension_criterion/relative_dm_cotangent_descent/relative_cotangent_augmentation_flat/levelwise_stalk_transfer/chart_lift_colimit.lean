module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_final
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_source_germ_cocone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_source_germ_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_germ_structure_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

/-- The stalk of the structure map of the ringed augmentation at `p` is the colimit
map of the function diagrams on all chart-lifts for `p`. Chart-lift morphisms
(`chartLiftHom`) require compatibility of the lift 2-isomorphisms over `X`, not
merely equality of underlying maps; no filteredness of the chart-lift category
is asserted. -/
@[blueprint "relative_cotangent_stalk_chart_lift_colimit"]
theorem chartLiftColimit (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    ∃ (eA : colimit (chartLiftSourceDiagram hS f hf a p) ≅
        ((p.sheafFiber (A := CommRingCat.{u + 1})).obj ((Sheaf.ringedInverseImage
          (relativeCotangentAugmentation hS f hf a hX).geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor))))
      (eB : colimit (chartLiftTargetDiagram hS f hf a p) ≅
        ((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf
            (strictifyRepresentedDiagram
              (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))),
      eA.hom ≫
            ((p.sheafFiber (A := CommRingCat.{u + 1})).map
              (relativeCotangentAugmentation hS f hf a hX).structureMap) =
        colimMap (chartLiftMap hS f hf a p) ≫ eB.hom := by
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let P := SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1}
  let ε := relativeCotangentAugmentation hS f hf a hX
  let O := structureSheafCommRing X.toSchPseudofunctor
  let W := (Sheaf.ringedInverseImage ε.geometric).obj O
  let H := chartLiftSourceDiagram hS f hf a p
  let _ : Functor.Final (chartLiftFunctor hS f hf a p) :=
    chartLiftFunctorFinal hS f hf a hX p
  obtain ⟨j, u, hu⟩ := chartLiftTargetDiagram_presheafFiber hS f hf a p
  obtain ⟨b, hb⟩ := chartLiftSourceGermCocone hS f hf a hX p j
  obtain ⟨r, hr, _⟩ := chartLiftSourceGermExtension hS f hf a hX p j
    (colimit H) (𝟙 _)
  have br : b ≫ r = 𝟙 _ := by
    apply colimit.hom_ext
    intro k
    apply (cancel_epi (eqToHom (j k))).1
    have step := congrArg (fun t => t ≫ r) (hb k)
    have h := step.trans (hr k)
    erw [Category.assoc, Category.assoc] at h
    exact h
  have rb : r ≫ b = 𝟙 _ := by
    obtain ⟨w, _, hw⟩ := chartLiftSourceGermExtension hS f hf a hX p j
      (p.sheafFiber.obj W) b
    refine (hw _ ?_).trans (hw _ ?_).symm
    · intro k
      erw [← Category.assoc, hr k, Category.assoc, Category.assoc, Category.id_comp]
    · intro k
      erw [Category.comp_id]
      exact (hb k).symm
  let s := p.presheafFiber.map (toSheafify (SimplicialSpaceEtaleSite.topology D) P)
  let e := (p.presheafToSheafCompSheafFiberIso CommRingCat.{u + 1}).symm.app P
  refine ⟨⟨b, r, br, rb⟩, u ≪≫ e, ?_⟩
  apply colimit.hom_ext
  intro k
  apply (cancel_epi (eqToHom (j k))).1
  erw [ι_colimMap_assoc]
  have a₁ := congrArg (fun t => t ≫ p.sheafFiber.map ε.structureMap) (hb k)
  have a₂ := congrArg (fun t => t ≫ s) (hu k)
  have h := a₁.trans ((chartLiftGermStructureMap hS f hf a hX p k).trans a₂.symm)
  erw [Category.assoc, Category.assoc, Category.assoc,
    Category.assoc ((chartLiftMap hS f hf a p).app k), Category.assoc (colimit.ι _ k)] at h
  exact h

end HodgeAtoms.Stack
