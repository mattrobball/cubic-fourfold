module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

/-- On a section germ the structure map of the augmentation is evaluated by
pullback along the lift to the total-site chart. -/
@[blueprint "chart_lift_germ_structure_map"]
theorem chartLiftGermStructureMap (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let P := SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1}
    let ε := relativeCotangentAugmentation hS f hf a hX
    let O := structureSheafCommRing X.toSchPseudofunctor
    let W := (Sheaf.ringedInverseImage ε.geometric).obj O
    let γ := fun k : ChartLift hS f hf a p =>
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op k.V) ≫
      CommRingCat.ofHom (cotangentPulledBackRingSections ε.geometric (A := O) (𝟙 W)
        ((relativeCechLiftIdentification hS f hf a hX k.V).inv.app (op k.U) k.lift)) ≫
      p.toPresheafFiber k.U k.x W.obj
    ∀ k : ChartLift hS f hf a p,
      γ k ≫ p.sheafFiber.map ε.structureMap =
        (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
          (globalFunctionsMap k.lift.liftedMap.hom)) ≫ p.toPresheafFiber k.U k.x P) ≫
            p.presheafFiber.map (toSheafify (SimplicialSpaceEtaleSite.topology D) P) := by
  intro D P ε O W γ k
  let l := (relativeCechLiftIdentification hS f hf a hX k.V).inv.app (op k.U) k.lift
  let η := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
  let ι := toSheafify (SimplicialSpaceEtaleSite.topology D) P
  let r := cotangentPulledBackRingSections ε.geometric (A := O) (𝟙 W) l
  let v := CommRingCat.ofHom ((ULift.ringEquiv.symm :
    globalFunctions k.U.obj.left.obj ≃+* ULift.{0} (globalFunctions k.U.obj.left.obj)).toRingHom.comp
      (globalFunctionsMap k.lift.liftedMap.hom))
  have hv : η.app (op k.V) ≫ CommRingCat.ofHom r ≫ ε.structureMap.hom.app (op k.U) =
      v ≫ ι.app (op k.U) := by
    have sq := cotangentPulledBackRingSections_square ε.geometric (𝟙 O) ε.structureMap
      (𝟙 W) ε.structureMap
      (congrArg (fun t => t ≫ ε.structureMap) ((Sheaf.ringedInverseImage ε.geometric).map_id O)) l
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    have ev := (cotangentPulledBackRingSections_exists ε.geometric ε.structureMap l).choose_spec
      (η.app (op k.V) s)
    have aug := (relativeCechLiftIdentification_spec hS f hf a hX).2
      k.V k.U k.lift s
    exact (DFunLike.congr_fun sq (η.app (op k.V) s)).trans (ev.trans aug)
  change (η.app (op k.V) ≫ CommRingCat.ofHom r ≫ p.toPresheafFiber k.U k.x W.obj) ≫
      p.presheafFiber.map ε.structureMap.hom =
    (v ≫ p.toPresheafFiber k.U k.x P) ≫ p.presheafFiber.map ι
  erw [Category.assoc, Category.assoc, p.toPresheafFiber_naturality ε.structureMap.hom,
    Category.assoc v, p.toPresheafFiber_naturality ι]
  let w := p.toPresheafFiber k.U k.x (SimplicialSpaceEtaleSite.structureSheaf D).obj
  have he := congrArg (fun t => t ≫ w) hv
  erw [Category.assoc, Category.assoc, Category.assoc v] at he
  exact he

end HodgeAtoms.Stack
