module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- First Chern Chow operation commutes with flat pullback. -/
@[blueprint "first_chern_chow_flat_pullback"]
theorem firstChow_flatPullback
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    @firstChernChowOperation K _ X hX
        (rationalSectionPullbackTarget g.left hX.1 hY.1 L)
        (isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1 L hL)
        (m + (n : ℤ))
        (rationalChowFlatPullback hX hY g hg n hn m γ) =
      cast (congrArg (rationalChowGroup X.X)
          (by omega : (m - 1) + (n : ℤ) = m + (n : ℤ) - 1))
        (rationalChowFlatPullback hX hY g hg n hn (m - 1)
          (firstChernChowOperation Y hY L m γ)) := by
  -- On a quotient class, the descended Chow operations agree with the cycle operations.
  have hChow : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (hZ : IsDeligneMumford Z.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
      (k : ℤ)
      (w : rationalCycleGroupDMStack Z hZ.1 hZ.2.1 hZ.2.2 k),
      firstChernChowOperation Z hZ M k
        ((rationalChowQuotientComparison Z hZ k).exists.choose
          (Submodule.Quotient.mk w)) =
        firstChernOperationDMStacks Z hZ M k w := by
    intro Z hZ M _ k w
    unfold firstChernChowOperation
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  have hFlat : ∀ (k : ℤ) (w : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k),
      rationalChowFlatPullback hX hY g hg n hn k
        ((rationalChowQuotientComparison Y hY k).exists.choose
          (Submodule.Quotient.mk w)) =
        (rationalChowQuotientComparison X hX (k + (n : ℤ))).exists.choose
          (Submodule.Quotient.mk
            (flatPullbackCycleMap hX hY g hg n hn
              (flat_pullback_dimension_over_field K hX hY g hg n hn) k w)) := by
    intro k w
    unfold rationalChowFlatPullback
    simp only [FlatPullback_mkQ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.mapQ_apply, Submodule.mkQ_apply]
  -- A Chow class is the image of a cycle class under the quotient comparison.
  obtain ⟨q, rfl⟩ := EquivLike.surjective
    (rationalChowQuotientComparison Y hY m).exists.choose γ
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (rationalEquivalenceSubspace K Y hY m) q
  simp only [Submodule.mkQ_apply]
  rw [hFlat]
  rw [hChow hY L m z]
  let pL := rationalSectionPullbackTarget g.left hX.1 hY.1 L
  have hpL := isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1 L hL
  convert firstChernOperationDMStacks_flatPullback hX hY g hg n hn L m z using 2
  exact @hChow X hX pL hpL (m + (n : ℤ))
    (flatPullbackCycleMap hX hY g hg n hn
      (flat_pullback_dimension_over_field K hX hY g hg n hn) m z)

end HodgeAtoms.Stack
