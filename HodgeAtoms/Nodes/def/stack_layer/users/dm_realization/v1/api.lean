module

import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.StackDefinitionBundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.StackDefinitionBundle
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The realization point map, with the native carrier and topology. -/
theorem points_map_continuous_native {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) :
    ∃ f : StackPoints X → StackPoints Y,
      @Continuous _ _ (StackPoints.instTopologicalSpace X)
        (StackPoints.instTopologicalSpace Y) f ∧
      ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
        f (StackPoints.ofScheme t s) =
          StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t φ) s :=
  points_map_continuous φ

/-- The bundled and native choices of the realization point map have the same surjectivity. -/
theorem points_map_surjective_iff_native {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) :
    Function.Surjective (Classical.choose (points_map_continuous φ)) ↔
      Function.Surjective (Classical.choose (points_map_continuous_native φ)) :=
  Iff.rfl

/-- The relative isomorphism presheaf `Isom_T(a, b)` is the equalizer of the two projections of
the representing algebraic space to `h_T`. -/
theorem SpaceRep.isomSpace_eq {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b) :
    R.isomSpace = CategoryTheory.Limits.equalizer R.toSource R.toBase := rfl

/-- The structure morphism `Isom_T(a, b) ⟶ h_T` is the equalizer inclusion followed by the
projection of the representing algebraic space to `h_T`. -/
theorem SpaceRep.isomToBase_eq {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b) :
    R.isomToBase = CategoryTheory.Limits.equalizer.ι R.toSource R.toBase ≫ R.toBase := rfl

end HodgeAtoms.Stack
