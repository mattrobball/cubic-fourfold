module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The second projection of a represented 2-fibre product intertwines, on point spaces,
the corresponding algebraic-space projection with the equivalence given by the
representation. -/
@[blueprint "closed_representation_intertwines"]
theorem closedRepresentationIntertwines {X Y : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X Y} {T : Scheme.{u}}
    {t : StackInGroupoids.Hom (schemeStack T) Y} (R : SpaceRep f t) :
    stackPointsMap (X := twoFibreProductStack f t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd f t :
          StackInGroupoids.Hom (twoFibreProductStack f t) (schemeStack T)) ∘
      stackPointsMap (X := ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
        (Y := twoFibreProductStack f t)
        (R.bicategoricalEquivalence.hom :
          StackInGroupoids.Hom (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
            (twoFibreProductStack f t)) =
      stackPointsMap (X := ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
        (Y := schemeStack T)
        (ofPresheafHom R.toBase :
          StackInGroupoids.Hom (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
            (schemeStack T)) := by
  exact @stackPointsMap_comp_of_iso
    (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}))
    (twoFibreProductStack f t) (schemeStack T)
    R.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd f t)
    (ofPresheafHom R.toBase) R.bicategoricalEquivalenceToBase

end HodgeAtoms.Stack
