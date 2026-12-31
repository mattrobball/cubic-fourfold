module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}


















/-- Pullback of a morphism of Cartesian finite locally free modules along a stack morphism. -/
def stackFiniteLocallyFree_pullbackMap {W Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) {M N : StackFiniteLocallyFreeModule Z}
    (φ : M.carrier ⟶ N.carrier) :
    (stackFiniteLocallyFree_pullback p M).carrier ⟶
      (stackFiniteLocallyFree_pullback p N).carrier where
  val := (PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map p) _).map φ.val


/-- The underlying presheaf morphism of a Cartesian pullback is restriction along the
induced functor of big sites. -/
theorem stackFiniteLocallyFree_pullbackMap_val {W Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) {M N : StackFiniteLocallyFreeModule Z}
    (φ : M.carrier ⟶ N.carrier) :
    (stackFiniteLocallyFree_pullbackMap p φ).val =
      (PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map p) _).map φ.val := by
  rfl

end HodgeAtoms.Stack
