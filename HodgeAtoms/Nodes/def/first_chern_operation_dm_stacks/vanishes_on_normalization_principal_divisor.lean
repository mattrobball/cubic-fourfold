module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_normal_scheme_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_normal_scheme_cover_pullback_principal_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.first_chern_operation_normal_scheme_stack_principal_divisor_eq_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On the source `S` of a normalization `ν : S ⟶ W` of an integral closed substack `W` of
dimension `m + 1`, the first Chern operation of any invertible sheaf `M` on `S` kills the
principal divisor of a nonzero rational function `f` on `W`. -/
@[blueprint "first_chern_operation_dm_stacks_vanishes_on_normalization_principal_divisor"]
theorem firstChernOperationDMStacks_principalDivisor_eq_zero
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (m : ℤ)
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf ν.source.X.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf ν.source.X.toSchPseudofunctor) M]
    (f : (substackFunctionField Y W)ˣ) :
    firstChernOperationDMStacks ν.source
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ M m
      (IntegralSubstack.principalDivisor K Y m W hW ν f) = 0 := by
  by_cases hm : 0 ≤ m
  · let hS : IsDeligneMumford ν.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
    obtain ⟨Z, p, hZInt, hZNorm, hpCover⟩ :=
      integralDMStack_exists_finiteNormalSchemeCover ν.source ν.sourceWhole ν.source_is_whole
    have : IsIntegral Z.left := hZInt
    have : TauCeti.AlgebraicGeometry.IsNormalScheme Z.left := hZNorm
    obtain ⟨hZ, hp, ZW, hZW_top, hZW_dim, νZ, g, q, hq_pos, hpush⟩ :=
      finiteNormalSchemeCover_exists_pullback_principalDivisor Y m hm W hW ν Z p hpCover f
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hsmul : q • firstChernOperationDMStacks ν.source hS M m
        (IntegralSubstack.principalDivisor K Y m W hW ν f) = 0 := by
      rw [← map_smul, ← hpush, firstChernOperationDMStacks_cyclePushforward]
      have hvan := @firstChernOperationDMStacks_normalSchemeStack_principalDivisor_eq_zero K _ Z
        hZInt hZNorm hpCover.2.2.2.1 hpCover.2.2.2.2.1 hpCover.2.2.2.2.2.1 hZ m hm ZW hZW_top
        hZW_dim νZ (rationalSectionPullbackTarget p.left hZ.1 hS.1 M)
        (isInvertible_rationalSectionPullbackTarget p.left hZ.1 hS.1 M hM) g
      rw [hvan, map_zero]
    exact (smul_eq_zero.mp hsmul).resolve_left hq_ne
  · have hzero : IntegralSubstack.principalDivisor K Y m W hW ν f = 0 := by
      ext D
      exact False.elim (hm D.2.2)
    rw [hzero, map_zero]

end HodgeAtoms.Stack
