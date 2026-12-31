module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Projection formula for the first Chern Chow operation under proper pushforward,
derived from the cycle-level projection formula
`firstChernOperationDMStacks_cyclePushforward` by passage to the rational Chow quotients:
both the first Chern Chow operation and the proper Chow pushforward are defined as the
linear maps descended from the cycle-level ones through the quotient comparisons, so their
values on a class are the cycle-level values on any representing cycle. -/
@[blueprint "first_chern_chow_proper_pushforward"]
theorem firstChow_properPushforward
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (α : rationalChowGroup X.X m) :
    firstChernChowOperation Y hY L m (chowProperPushforward K m hX hY p hp α) =
      chowProperPushforward K (m - 1) hX hY p hp
        (@firstChernChowOperation K _ X hX
          (rationalSectionPullbackTarget p.left hX.1 hY.1 L)
          (isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1 L hL) m α) := by
  -- On a quotient class, the descended Chow operations agree with the cycle operations.
  have hChow : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      (w : rationalCycleGroupDMStack Z hZ.1 hZ.2.1 hZ.2.2 m),
      firstChernChowOperation Z hZ M m
        ((rationalChowQuotientComparison Z hZ m).exists.choose
          (Submodule.Quotient.mk w)) =
        firstChernOperationDMStacks Z hZ M m w := by
    intro Z hZ M _ w
    unfold firstChernChowOperation
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  have hPush : ∀ (w : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 m),
      chowProperPushforward K m hX hY p hp
        ((rationalChowQuotientComparison X hX m).exists.choose
          (Submodule.Quotient.mk w)) =
        (rationalChowQuotientComparison Y hY m).exists.choose
          (Submodule.Quotient.mk (cyclePushforward hX hY p hp m w)) := by
    intro w
    unfold chowProperPushforward
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
  -- A Chow class is the image of a cycle class under the quotient comparison.
  obtain ⟨q, rfl⟩ := EquivLike.surjective
    (rationalChowQuotientComparison X hX m).exists.choose α
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (rationalEquivalenceSubspace K X hX m) q
  simp only [Submodule.mkQ_apply]
  let pL := rationalSectionPullbackTarget p.left hX.1 hY.1 L
  have hpL := isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1 L hL
  rw [hPush, hChow]
  convert (firstChernOperationDMStacks_cyclePushforward hX hY p hp L m z) using 2
  exact @hChow X hX pL hpL z

end HodgeAtoms.Stack
