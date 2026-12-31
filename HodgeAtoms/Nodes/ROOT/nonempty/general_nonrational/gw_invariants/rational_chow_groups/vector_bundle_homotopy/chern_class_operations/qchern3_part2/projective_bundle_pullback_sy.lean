module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre_Y unfolding for rank r' + 1: push-pull-cap-pull. -/
@[blueprint "projective_bundle_pullback_sy"]
theorem projectiveBundlePullbackSY
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    let QY := stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
    let q := stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
    let hQY : IsDeligneMumford QY.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack QY ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack QY :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF),
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF),
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)⟩
    let hqProper : IsProperMorphismDMStacks hQY hY q :=
      stackProjectiveBundle_isProper hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
    let hqFlat : IsFlatMorphismDMStacks q.left :=
      stackProjectiveBundle_isFlat hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
    let hqDim : IsPureRelativeDimensionDMStacks q.left r' :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 (stackFiniteLocallyFree_toEtale F)
        (Nat.succ_pos r') (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)
    let hO1_inst : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf QY.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting) :=
      etaleModuleHasRank_one_isInvertible _
        (stackFiniteLocallyFree_toEtale_hasRank hQY.1
          (stackTautologicalLineSubbundle Y hY.1 F hF).twisting 1
          (stackTautologicalLineSubbundle Y hY.1 F hF).twisting_rank_eq)
    (segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m γ =
      cast (congrArg (rationalChowGroup Y.X)
        (by push_cast; omega : m + (r' : ℤ) - (e : ℤ) =
          m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
      (chowProperPushforward K (m + (r' : ℤ) - (e : ℤ)) hQY hY q hqProper
        (firstChernChowOperationIter QY hQY
          (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting)
          e (m + (r' : ℤ))
          (rationalChowFlatPullback hQY hY q hqFlat r' hqDim m γ))) := by
  dsimp only
  have hcast : ∀ (Z : StackOver (Spec (CommRingCat.of K))) {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Z.X a),
      (((h ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a) :
        rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b)) x) =
        cast (congrArg (rationalChowGroup Z.X) h) x := by
    intro Z a b h x
    cases h
    rfl
  dsimp [segreOperationsDMStacks]
  rw [hcast]

end HodgeAtoms.Stack
