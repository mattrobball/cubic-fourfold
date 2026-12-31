module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.local_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.local_stalk_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.stalk_map_flat

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- At every point of the total small étale site of the Čech presentation of a smooth
atlas, the stalk ring map of the structure map of the ringed augmentation is
faithfully flat. -/
@[blueprint "relative_cotangent_augmentation_stalk_faithfully_flat"]
theorem relativeCotangentAugmentation_stalkFaithfullyFlat
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 X.toSchPseudofunctor) a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a n).1.2)
    let J := SimplicialSpaceEtaleSite.topology D
    ∀ (p : J.Point.{u + 1}),
      RingHom.FaithfullyFlat
        (((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (relativeCotangentAugmentation hX.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap).hom) := by
  intro D J p
  have hflat : RingHom.Flat
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (relativeCotangentAugmentation hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap).hom) := by
    exact HodgeAtoms.Stack.relativeCotangentAugmentation_stalkMap_flat_of_levelwiseSmooth
      hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a hX
      (fun n => HodgeAtoms.Stack.relativeCotangentAugmentation_stalkMap_flat
        hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a n)
      p
  have hfaithfullyFlat : RingHom.FaithfullyFlat
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (relativeCotangentAugmentation hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap).hom) := by
    let φ := (((p.sheafFiber (A := CommRingCat.{u + 1})).map
      (relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap).hom)
    let A : Type (u + 1) := ↑((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage
        (relativeCotangentAugmentation hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor)))
    let B : Type (u + 1) := ↑((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (SimplicialSpaceEtaleSite.structureSheaf D))
    have hrings := relativeCotangentAugmentation_stalkRings_local
      hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX p
    have hlocal := relativeCotangentAugmentation_stalkMap_local
      hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX p
    have hA : IsLocalRing A := hrings.1
    have hB : IsLocalRing B := hrings.2
    letI : Algebra A B := φ.toAlgebra
    have hflatAlg : RingHom.Flat (algebraMap A B) := by
      change RingHom.Flat φ
      exact hflat
    letI : Module.Flat A B :=
      (RingHom.flat_algebraMap_iff (R := A) (S := B)).mp hflatAlg
    have hloc : IsLocalHom φ := hlocal
    letI : IsLocalRing A := hA
    letI : IsLocalRing B := hB
    have hlocAlg : IsLocalHom (algebraMap A B) := by
      change IsLocalHom φ
      exact hloc
    letI : IsLocalHom (algebraMap A B) := hlocAlg
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact hfaithfullyFlat

end HodgeAtoms.Stack
