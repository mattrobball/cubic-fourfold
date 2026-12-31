module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.whole_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.function_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.generic_stabilizer

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The coarse package for the source `S = W~` of a normalization datum `ν : W~ ⟶ W` of an
integral closed substack `W` of dimension `k + 1` over a field `K`: a coarse moduli space
`(M, π)` of `S` with `π` proper, the whole closed substack of `M` as an integral closed
substack of dimension `k + 1`, a normalization datum of that whole substack, an isomorphism
of the function fields of `W` and of the whole substack of `M`, and equality of the generic
stabilizer orders of `W` and of `S` (they agree over the dense open where `ν` is an
equivalence). No divisor formula is asserted here. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_package"]
theorem coarseModuli_package {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) :
    ∃ (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
      (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
      (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
      (_ : coarseModuliSpaceDMStack ν.source
        ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
        ν.sourceWhole.isFiniteType M.left π.left)
      (hπ : IsProperMorphismDMStacks
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ hM π)
      (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (_ : MWhole.W.objects.prop = ⊤)
      (hMdim : MWhole.dimension =
        if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
      (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
      (e : substackFunctionField X W ≃+* substackFunctionField (StackOver.ofAlgSpace M) MWhole),
      genericStabilizerOrder X W = genericStabilizerOrder ν.source ν.sourceWhole := by
  obtain ⟨M, π, hM, hCoarse, hπ⟩ := coarsePackage_coarseData k hk W hW ν
  obtain ⟨MWhole, hTop, hMdim⟩ := coarsePackage_wholeDimension k hk W hW ν M π hM hCoarse
  obtain ⟨νM⟩ := dmStackNormalization_exists K (StackOver.ofAlgSpace M) MWhole
  obtain ⟨e⟩ := coarsePackage_functionField k hk W hW ν M π hM hCoarse MWhole hTop
  have hstab := coarsePackage_genericStabilizer k hk W hW ν
  exact ⟨M, π, hM, hCoarse, hπ, MWhole, hTop, hMdim, νM, e, hstab⟩

end HodgeAtoms.Stack
