module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.one

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- If cutting once gives the pushforward of a class from a model of the
hyperplane, all further powers may be computed on that model. -/
theorem firstChernChowOperationIter_hyperplane_step
    {K : Type u} [Field K] {Q D P : StackOver (Spec (CommRingCat.of K))}
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsSeparatedDMFiniteType D) (hP : IsSeparatedDMFiniteType P)
    (e : StackOver.Hom Q D) (i : StackOver.Hom D P)
    (he : IsProperMorphismDMStacks hQ hD e) (hi : IsProperMorphismDMStacks hD hP i)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (M : SheafOfModules.{u + 1} (structureSheaf Q.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Q.X.toSchPseudofunctor) M]
    (line : Nonempty (rationalSectionPullbackTarget e.left hQ.1 hD.1
      (rationalSectionPullbackTarget i.left hD.1 hP.1 L) ≅ M))
    {a b : ℤ} (hab : a - 1 = b) (x : rationalChowGroup P.X a) (y : rationalChowGroup Q.X b)
    (cap : rationalChowReindex hab (firstChernChowOperation P hP L a x) =
      chowProperPushforward K b hD hP i hi (chowProperPushforward K b hQ hD e he y))
    (r : ℕ) :
    rationalChowReindex (by omega : a - ((r+1 : ℕ) : ℤ) = b - (r : ℤ))
      (firstChernChowOperationIter P hP L (r+1) a x) =
    chowProperPushforward K _ hD hP i hi (chowProperPushforward K _ hQ hD e he
      (firstChernChowOperationIter Q hQ M r b y)) := by
  let N := rationalSectionPullbackTarget i.left hD.1 hP.1 L
  have hN := isInvertible_rationalSectionPullbackTarget i.left hD.1 hP.1 L hL
  have hE := isInvertible_rationalSectionPullbackTarget e.left hQ.1 hD.1 N hN
  obtain ⟨l⟩ := line
  have hp := firstChernChowOperationIter_properPushforward hD hP i hi L r b
    (chowProperPushforward K b hQ hD e he y)
  have hq := @firstChernChowOperationIter_properPushforward K _ Q D hQ hD e he N hN r b y
  dsimp only at hp hq
  rw [@firstChernChowOperationIter_iso_congr K _ Q hQ _ M hE hM l r b] at hq
  rw [hq, hp, ← cap]
  have h1 : a - ((1 : ℕ) : ℤ) = b := by omega
  have hone : rationalChowReindex h1 (firstChernChowOperationIter P hP L 1 a x) =
      rationalChowReindex hab (firstChernChowOperation P hP L a x) := by
    rw [firstChernChowOperationIter_one P hP L a x,
      ← rationalChowReindex_apply (X := P.X) (by omega : a - 0 - 1 = a - ((1 : ℕ) : ℤ)),
      ← rationalChowReindex_apply (X := P.X) (by omega : a = a - ((0 : ℕ) : ℤ)),
      firstChernChowOperation_reindex P hP L
        (by omega : a = a - ((0 : ℕ) : ℤ)) (by omega : a - 1 = a - ((0 : ℕ) : ℤ) - 1),
      rationalChowReindex_trans, rationalChowReindex_trans]
  rw [← hone, firstChernChowOperationIter_reindex P hP L r h1 (by omega),
    firstChernChowOperationIter_add, rationalChowReindex_trans]
  exact (show ∀ (s : ℕ) (hs : s = 1 + r),
      rationalChowReindex (by omega : a - (s : ℤ) = b - (r : ℤ))
        (firstChernChowOperationIter P hP L s a x) =
      rationalChowReindex (by omega : a - ((1+r : ℕ) : ℤ) = b - (r : ℤ))
        (firstChernChowOperationIter P hP L (1+r) a x) from
    fun s hs => by subst s; rfl) (r+1) (Nat.add_comm r 1)

end HodgeAtoms.Stack
