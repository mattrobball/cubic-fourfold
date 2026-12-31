module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory





/-- The isomorphism of obstruction complexes over a commuting base change, intertwining
their obstruction morphisms via the canonical relative cotangent comparison. -/
structure RelativePerfectObstructionTheory.Pullback
    {X Y X' Y' : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X Y} {f' : StackInGroupoids.Hom X' Y'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hY : IsAlgebraicStack Y} {hY' : IsAlgebraicStack Y'}
    (E : RelativePerfectObstructionTheory f hX hY)
    (E' : RelativePerfectObstructionTheory f' hX' hY')
    (g : StackInGroupoids.Hom X' X) (b : StackInGroupoids.Hom Y' Y)
    (square : (g ≫ f : X'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) ≅ f' ≫ b) where
  cotangentIsIso : IsIso
    (RelativeDmCotangentDescent hX hX' hY hY' f f' g b square
      E.presentation E'.presentation).val
  comparison : (dmStackDerivedPullback g hX hX').obj (DerivedCategory.Q.obj E.resolution) ≅ DerivedCategory.Q.obj E'.resolution
  commutes : comparison.hom ≫ E'.morphism =
    (dmStackDerivedPullback g hX hX').map E.morphism ≫
      (RelativeDmCotangentDescent hX hX' hY hY' f f' g b square
        E.presentation E'.presentation).val

end HodgeAtoms.Stack
