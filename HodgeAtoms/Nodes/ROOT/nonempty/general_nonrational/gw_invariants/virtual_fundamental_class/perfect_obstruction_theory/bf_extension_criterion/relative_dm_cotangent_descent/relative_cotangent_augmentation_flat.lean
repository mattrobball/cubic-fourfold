module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.flat_of_stalk_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.stalk_map_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- For a representable morphism `f : X ⟶ S` from a Deligne–Mumford stack to an
algebraic stack and a smooth atlas `a` of `S`, the ringed augmentation `ε` from the
total small étale site of the pulled-back Čech presentation to the small étale topos
of `X` is flat: the total structure sheaf is flat over `ε⁻¹ O_X`. -/
@[blueprint "relative_cotangent_augmentation_flat"]
theorem relativeCotangentAugmentation_flat
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let R := SimplicialSpaceEtaleSite.structureSheaf D
    let ε := relativeCotangentAugmentation hS f hf a hX
    _root_.Flat.{u + 1} ((Sheaf.ringedInverseImage ε.geometric).obj
      (structureSheafCommRing X.toSchPseudofunctor))
      ((SheafOfModules.pushforward
        ((sheafCompose (SimplicialSpaceEtaleSite.topology D)
            (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
            (SimplicialSpaceEtaleSite.topology D)).inv.app
            (ringCatSheaf R))).obj
        (SheafOfModules.unit (ringCatSheaf R))) := by
  dsimp only
  refine flat_of_stalkMap_flat.{u + 1}
      (relativeCotangentAugmentation hS f hf a hX).structureMap
      (relativeCotangentAugmentation_points_conservative hS f hf a) ?_
  intro p _hp
  exact relativeCotangentAugmentation_stalkMap_flat_of_levelwiseSmooth hS f hf a hX
    (fun n => relativeCotangentAugmentation_stalkMap_flat hS f hf a n) p

end HodgeAtoms.Stack
