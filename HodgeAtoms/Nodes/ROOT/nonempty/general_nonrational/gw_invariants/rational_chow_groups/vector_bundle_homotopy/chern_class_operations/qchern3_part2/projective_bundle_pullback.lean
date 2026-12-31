module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_succ
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre operations commute with flat pullback along projective bundle projections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback"]
theorem segreOperations_projectiveBundlePullback
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (m : ℤ) (e : ℕ) :
    let S := (segreOperationsDMStacks Y hY F r hF).1
    ∀ {ρ : ℕ} (hρ : 1 ≤ ρ)
      (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      (hG : EtaleModuleHasRank G ρ),
      let P := (stackProjectiveBundleStack Y hY.1 G hG)
      let p := (stackProjectiveBundleProj Y hY.1 G hG)
      let hP : IsDeligneMumford P.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 G hG,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 G hG,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 G hG⟩
      let hpFlat : IsFlatMorphismDMStacks p.left :=
        stackProjectiveBundle_isFlat hY.1 G hG
      let hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
        stackProjectiveBundle_isPureRelativeDimension hY.1 G (Nat.pos_of_ne_zero (by omega)) hG
      let pF := stackFiniteLocallyFree_pullback p.left F
      have hpF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (pF.pullback x).rank t = r :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
      ∀ γ : rationalChowGroup Y.X m,
        cast (congrArg (rationalChowGroup P.X)
            (by omega : m + (r : ℤ) - 1 - (e : ℤ) + ((ρ - 1 : ℕ) : ℤ) =
              m + ((ρ - 1 : ℕ) : ℤ) + (r : ℤ) - 1 - (e : ℤ)))
          (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim
            (m + (r : ℤ) - 1 - (e : ℤ)) (S e m γ)) =
        (segreOperationsDMStacks P hP pF r hpF).1 e (m + ((ρ - 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ) := by
  dsimp only
  intro ρ hρ G hG γ
  have cast_zero : ∀ (X : StackOver (Spec (CommRingCat.of K))) {a b : ℤ} (h : a = b),
      cast (congrArg (rationalChowGroup X.X) h) (0 : rationalChowGroup X.X a) = 0 := by
    intro X a b h
    cases h
    rfl
  cases r with
  | zero =>
    dsimp [segreOperationsDMStacks] at *
    simp only [map_zero]
    exact cast_zero _ (by omega)
  | succ r' =>
    exact segreOperations_projectiveBundlePullback_succ Y hY F r' hF m e hρ G hG γ

end HodgeAtoms.Stack
