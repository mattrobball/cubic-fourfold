module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The map of the bases of a theory as a summand of itself is the identity. -/
theorem TheorySummand.refl_base {X A : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    (E : RelativePerfectObstructionTheory i hX hA) :
    (TheorySummand.refl E).base = 𝟙 A.toSchPseudofunctor := by
  rfl

/-- The map of the bases of a composite of summands is the composite of the maps of the bases. -/
theorem TheorySummand.comp_base {X A Y D P D' : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {hY : IsDeligneMumford Y} {hD : IsAlgebraicStack D}
    {hP : IsDeligneMumford P} {hD' : IsAlgebraicStack D'}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {k' : P.toSchPseudofunctor ⟶ D'.toSchPseudofunctor}
    {E : RelativePerfectObstructionTheory i hX hA}
    {G : RelativePerfectObstructionTheory k hY hD}
    {G' : RelativePerfectObstructionTheory k' hP hD'}
    {π : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {x : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (S : TheorySummand E G π) (T : TheorySummand G G' x) :
    (S.comp T).base = T.base ≫ S.base := by
  rfl

end HodgeAtoms.Stack
