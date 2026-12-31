module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The bases of two summands of a relative obstruction theory form a product:
the two base maps are the two projections of a 2-Cartesian square over the
base scheme. -/
structure TheorySummand.IsProduct {S : Scheme.{0}} {X Y P : StackInGroupoids.{0}}
    {A B D : StackOver S}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A.X}
    {hY : IsDeligneMumford Y} {hB : IsAlgebraicStack B.X}
    {hP : IsDeligneMumford P} {hD : IsAlgebraicStack D.X}
    {i : X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor}
    {j : Y.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor}
    {k : P.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor}
    {E : RelativePerfectObstructionTheory i hX hA}
    {F : RelativePerfectObstructionTheory j hY hB}
    {G : RelativePerfectObstructionTheory k hP hD}
    {x : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {y : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (L : TheorySummand E G x) (R : TheorySummand F G y) : Prop where
  cart : ∃ (u : StackOver.Hom D A) (v : StackOver.Hom D B),
    IsTwoCartesian u.left v.left A.toBase B.toBase ∧ L.base = u.left ∧ R.base = v.left

end HodgeAtoms.Stack
