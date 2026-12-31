module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Segre operations of a module of rank `r' + 1`, presented by its projective bundle `P`, the
projection `p` and the twisting line `L`: `S_e(γ) = p_* (c_1(L)^e ∩ p^* γ)`. -/
theorem exists_segreModel
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1) :
    ∃ (P : StackOver (Spec (CommRingCat.of K)))
      (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (p : StackOver.Hom P Y) (hp : IsProperMorphismDMStacks hP hY p)
      (hpf : IsFlatMorphismDMStacks p.left) (hpd : IsPureRelativeDimensionDMStacks p.left r')
      (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
      (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L),
      (P = stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF) ∧
        HEq p (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF)) ∧
        HEq L (stackFiniteLocallyFree_toEtale
          (stackTautologicalLineSubbundle Y hY.1 F hF).twisting)) ∧
      ∀ (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m),
        (segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m γ =
          cast (congrArg (rationalChowGroup Y.X)
              (by omega : m + (r' : ℤ) - (e : ℤ) = m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
            (chowProperPushforward K _ hP hY p hp
              (firstChernChowOperationIter P hP L e (m + (r' : ℤ))
                (rationalChowFlatPullback hP hY p hpf r' hpd m γ))) := by
  have hcast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      ((h ▸ (LinearMap.id : rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X a)) :
          rationalChowGroup Y.X a →ₗ[ℚ] rationalChowGroup Y.X b) x =
        cast (congrArg (rationalChowGroup Y.X) h) x := by
    intro a b h x; subst h; rfl
  exact ⟨stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF),
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 _ _,
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 _ _,
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 _ _⟩,
    stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F (r' + 1) hF),
    stackProjectiveBundle_isProper hY _ _,
    stackProjectiveBundle_isFlat hY.1 _ _,
    stackProjectiveBundle_isPureRelativeDimension hY.1 _ (Nat.succ_pos r') _,
    stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 F hF).twisting,
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank
      (stackProjectiveBundle_isDeligneMumford hY.1 _ _)
      (stackTautologicalLineSubbundle Y hY.1 F hF).twisting 1
      (stackTautologicalLineSubbundle Y hY.1 F hF).twisting_rank_eq),
    ⟨rfl, HEq.rfl, HEq.rfl⟩, fun m e γ => hcast _ _⟩

end HodgeAtoms.Stack
