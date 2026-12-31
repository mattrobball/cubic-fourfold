module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

@[expose] public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward to `Y` takes the cycle of a principal divisor from the normalization
of an integral closed substack of `X` into the rational-equivalence subspace of `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward"]
theorem principal_divisor_pushforward {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (r : (substackFunctionField X W)ˣ) :
    cyclePushforward hX hY p hp k
      (cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
        hX (show ν.source.toOver ⟶ X.toOver from
          ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
        (normalization_pushforward_proper X W ν) k
        (principalDivisor K X k W hW ν r)) ∈
      rationalEquivalenceSubspace K Y hY k := by
  obtain ⟨V, hWs, hVs, factor, hfactor, hcomm, hdense⟩ :=
    reducedImageFactorization hX hY p hp W
  by_cases hVdim : V.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥
  · obtain ⟨ν', r', c, h⟩ := principal_divisor_pushforward_of_image_dim_eq hX hY p hp k W hW ν r V
      hWs hVs factor hfactor hcomm hdense hVdim
    rw [h, rationalEquivalenceSubspace_eq]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨V, hVdim, ν', r', rfl⟩)
  · rw [principal_divisor_pushforward_of_image_dim_ne hX hY p hp k W hW ν r V
      hWs hVs factor hfactor hcomm hdense hVdim]
    exact Submodule.zero_mem _

end HodgeAtoms.Stack
