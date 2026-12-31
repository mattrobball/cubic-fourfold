module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.divisor_formula_of_comparison

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The divisor formula for a coarse moduli space `(M, π)` of the source `S = W~` of a
normalization datum `ν : W~ ⟶ W` of an integral closed substack `W` of dimension `k + 1`
over a field `K`, given the whole coarse package: for every unit `r` of the function field
of `W`, `π` pushes the principal divisor of `r` on `S` forward to `e(W)⁻¹` times the pushforward
of the principal divisor of `e(r)` on the normalization of the whole substack of `M`, where
`e` is the unique isomorphism satisfying `π* ∘ e = ν*` on function fields.
The coefficient computation is the
ramification-index times residue-degree identity at each codimension-one point of `M`,
after base change to its strict henselization, where the pullback of `S` is a finite-group
quotient of a strictly henselian discrete valuation ring. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula"]
theorem coarseModuli_divisor_formula {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (hstab : genericStabilizerOrder X W =
      genericStabilizerOrder ν.source ν.sourceWhole) :
    let comparison (e : substackFunctionField X W ≃+*
        substackFunctionField (StackOver.ofAlgSpace M) MWhole) : Prop :=
      ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
          π.left) ∧
        StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
          (ν.fieldIso.toRingHom.comp e.symm.toRingHom)
    (∃! e, comparison e) ∧
      ∀ e, comparison e → ∀ r : (substackFunctionField X W)ˣ,
        cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ hM π hπ k
          (principalDivisor K X k W hW ν r) =
        ((genericStabilizerOrder X W : ℚ)⁻¹) •
          cyclePushforward
            ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
              νM.sourceWhole.isFiniteType⟩
            hM
            (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
              νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W)
            (normalization_pushforward_proper (StackOver.ofAlgSpace M) MWhole νM) k
            (principalDivisor K (StackOver.ofAlgSpace M) k MWhole hMdim νM
              (Units.map e.toMonoidHom r)) := by
  exact ⟨coarseModuli_divisorFormula_comparison_existsUnique W ν M π hM hCoarse MWhole hMtop,
    coarseModuli_divisorFormula_of_comparison k hk W hW ν M π hM hCoarse hπ MWhole hMtop
      hMdim νM hstab⟩

end HodgeAtoms.Stack
