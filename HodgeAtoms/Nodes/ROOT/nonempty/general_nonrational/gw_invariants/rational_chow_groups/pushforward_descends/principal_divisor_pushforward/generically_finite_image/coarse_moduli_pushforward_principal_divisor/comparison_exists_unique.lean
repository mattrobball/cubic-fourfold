module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.lift_coarse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.unique

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Existence and uniqueness of the comparison isomorphism for a coarse moduli space
`(M, π)` of the source `S = W~` of a normalization datum: `π` factors up to
2-isomorphism through the inclusion of the whole closed substack of `M`, and there is
a unique isomorphism `e` of function fields with `ν* ∘ e⁻¹` the pullback along the
factorization. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.comparison_exists_unique"]
theorem coarseModuli_divisorFormula_comparison_existsUnique {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤) :
    let comparison (e : substackFunctionField X W ≃+*
        substackFunctionField (StackOver.ofAlgSpace M) MWhole) : Prop :=
      ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
          π.left) ∧
        StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
          (ν.fieldIso.toRingHom.comp e.symm.toRingHom)
    ∃! e, comparison e := by
  obtain ⟨π₀, hmod, hSrcCoarse, hMCoarse⟩ :=
    coarseModuli_divisorFormula_comparison_liftCoarse W ν M π hM hCoarse MWhole hMtop
  obtain ⟨e, he⟩ :=
    coarseModuli_divisorFormula_comparison_pullbackExists W ν M π hM hCoarse MWhole hMtop
      π₀ hmod hSrcCoarse hMCoarse
  refine ⟨e, ⟨π₀, hmod, he⟩, ?_⟩
  intro e' he'
  obtain ⟨π₀', hmod', he'⟩ := he'
  exact coarseModuli_divisorFormula_comparison_unique W ν M π MWhole e' e
    ⟨π₀', hmod', he'⟩ ⟨π₀, hmod, he⟩

end HodgeAtoms.Stack
