module

import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex

public section

universe u v uA vA

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- `overPullbackCochainComplex J X A` is the degreewise application of
`GrothendieckTopology.overPullback J A X` to integer-indexed cochain complexes,
for any proof that it preserves the abelian zero morphisms. -/
theorem overPullbackCochainComplex_eq_mapHomologicalComplex
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (X : C) (A : Type uA) [Category.{vA} A]
    [Preadditive A]
    [hJ : Abelian (Sheaf J A)] [hX : Abelian (Sheaf (J.over X) A)]
    (hZero : @Functor.PreservesZeroMorphisms _ _ _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hJ.toPreadditive)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hX.toPreadditive)
      (GrothendieckTopology.overPullback J A X)) :
    overPullbackCochainComplex J X A =
      @Functor.mapHomologicalComplex ℤ _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hJ.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hX.toPreadditive)
        (GrothendieckTopology.overPullback J A X) hZero (.up ℤ) := by
  unfold overPullbackCochainComplex
  rfl

end HodgeAtoms.Stack
