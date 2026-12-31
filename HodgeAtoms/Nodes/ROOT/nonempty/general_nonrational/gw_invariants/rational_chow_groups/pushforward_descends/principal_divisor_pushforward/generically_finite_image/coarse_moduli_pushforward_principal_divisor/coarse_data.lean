module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_proper

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Coarse data for the source `S = W~` of a normalization datum `ν : W~ ⟶ W`: a coarse
moduli space `(M, π)` of `S` over a field `K`, with `M` Deligne--Mumford, separated and of
finite type over `K`, and `π` proper. This is Keel--Mori existence applied to `S` (which is
Deligne--Mumford, separated and of finite type by the fields of `ν.sourceWhole`), plus
properness of a coarse map to a separated finite-type algebraic space. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_package.coarse_data"]
theorem coarsePackage_coarseData {K : Type u} [Field K]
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
        ν.sourceWhole.isFiniteType M.left π.left),
      IsProperMorphismDMStacks
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ hM π := by
  obtain ⟨M, π, hSepM, hFTM, hCoarse⟩ := coarseModuliSpace_exists ν.source
    ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated ν.sourceWhole.isFiniteType
  have hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) :=
    ⟨algebraicSpace_isDeligneMumford M.left, hSepM, hFTM⟩
  refine ⟨M, π, hM, hCoarse, ?_⟩
  exact coarseMap_isProper
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩ M hM π hCoarse

end HodgeAtoms.Stack
