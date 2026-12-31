module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

@[expose] public section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Compatibility with the canonical cotangent arrow, including for nonflat base change. -/
@[blueprint "relative_obstruction_base_change_compatibility"]
def RelativePerfectObstructionTheory.IsBaseChangeCompatible
    {X B X' B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (E' : RelativePerfectObstructionTheory p' hX' hB')
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i) : Prop :=
  ∃ comparison : (dmStackDerivedPullback g hX hX').obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj E'.resolution,
    comparison.hom ≫ E'.morphism =
      (dmStackDerivedPullback g hX hX').map E.morphism ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation E'.presentation).val

end HodgeAtoms.Stack
