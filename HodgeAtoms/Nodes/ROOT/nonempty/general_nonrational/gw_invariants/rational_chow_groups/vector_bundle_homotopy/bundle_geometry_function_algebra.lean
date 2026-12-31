module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "𝒪[" X "]" =>
  Stack.StackBigFlatSite.structureSheaf (StackInGroupoids.toSchPseudofunctor X)
    (StackInGroupoids.isGroupoid X)

/-- For a given total-stack geography, a function-algebra package consists of a sheaf of
commutative rings on the big fppf site of the base, its evaluation to the structure sheaf of the
total stack, the right Kan extension property, a unit from the structure sheaf of the base, and
the identity obtained by restricting that unit along the projection and then evaluating. -/
@[blueprint "bundle_geometry_function_algebra"]
structure BundleFunctionAlgebra {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule X} (G : BundleTotalGeography X hX r E) where
  algebra : Sheaf ((forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
    CommRingCat.{u}
  evaluate : (map G.proj).op ⋙ algebra.obj ⟶ 𝒪[G.total].obj
  isDirectImage : algebra.obj.IsRightKanExtension evaluate
  unit : 𝒪[X] ⟶ algebra
  unit_evaluate : Functor.whiskerLeft (map G.proj).op unit.hom ≫ evaluate =
    𝟙 (𝒪[G.total].obj)

end HodgeAtoms.Stack
