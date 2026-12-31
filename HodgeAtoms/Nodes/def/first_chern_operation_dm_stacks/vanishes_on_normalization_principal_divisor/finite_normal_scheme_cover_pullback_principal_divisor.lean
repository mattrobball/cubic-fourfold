module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_topologicalKrullDim_eq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_scheme_stack_data
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_function_field_pullback_unit
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_pushforward_principal_divisor_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a finite surjective cover `p : X_Z ⟶ S` of the normalization source `S = ν.source` by a
normal integral scheme `Z` over `Spec K`, pulling back a nonzero rational function `f` on `W`
produces a principal divisor on `X_Z` whose proper pushforward along `p` equals a positive rational
multiple of the principal divisor of `f` on `S`. -/
@[blueprint "finite_normal_scheme_cover_pullback_principal_divisor"]
theorem finiteNormalSchemeCover_exists_pullback_principalDivisor
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (m : ℤ) (hm : 0 ≤ m)
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ν.source)
    (hpCover : IsFiniteSurjectiveSchemeCoverDMStack ν.source Z p)
    (f : (substackFunctionField Y W)ˣ) :
    let X_Z := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
    let hS : IsDeligneMumford ν.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩
    ∃ (hZ : IsDeligneMumford X_Z.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack X_Z ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack X_Z)
      (hp : IsProperMorphismDMStacks hZ hS p)
      (ZW : IntegralSubstack.IntegralClosedSubstack X_Z)
      (_ : ZW.W.objects.prop = ⊤)
      (hZW_dim : ZW.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
      (νZ : IntegralSubstack.normalizationDatum X_Z ZW)
      (g : (substackFunctionField X_Z ZW)ˣ)
      (q : ℚ),
      0 < q ∧
      cyclePushforward hZ hS p hp m
        (cyclePushforward
          ⟨νZ.sourceWhole.isDeligneMumford, νZ.sourceWhole.isSeparated,
            νZ.sourceWhole.isFiniteType⟩
          hZ
          (show νZ.source.toOver ⟶ X_Z.toOver from
            νZ.nu ≫ ClosedSubstack.inclusionOver X_Z ZW.W)
          (normalization_pushforward_proper X_Z ZW νZ) m
          (IntegralSubstack.principalDivisor K X_Z m ZW hZW_dim νZ g)) =
        q • IntegralSubstack.principalDivisor K Y m W hW ν f := by
  have hdimZ := finiteCover_topologicalKrullDim_eq Y m hm W hW ν Z p hpCover
  obtain ⟨hZ, hp, ZW, htop, hZW_dim, νZ, -⟩ :=
    finiteCover_schemeStackData Y m hm W hW ν Z p hpCover hdimZ
  obtain ⟨gZ, hcomm, ψ, hψ, g, hg⟩ :=
    finiteCover_exists_pullbackUnit Y m hm W hW ν Z p hpCover f ZW htop
  obtain ⟨q, hq, heq⟩ :=
    finiteCover_pushforward_pullback_principalDivisor Y m hm W hW ν Z p hpCover f
      hZ hp ZW htop hZW_dim νZ gZ hcomm ψ hψ g hg
  exact ⟨hZ, hp, ZW, htop, hZW_dim, νZ, g, q, hq, heq⟩

end HodgeAtoms.Stack
