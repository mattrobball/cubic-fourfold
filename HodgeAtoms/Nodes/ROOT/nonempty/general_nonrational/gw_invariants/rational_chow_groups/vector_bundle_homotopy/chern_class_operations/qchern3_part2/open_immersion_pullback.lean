module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pullback_succ

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre operations commute with flat pullback along representable open immersions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pullback"]
theorem segreOperations_openImmersionPullback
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
    ∀ (Y' : StackOver (Spec (CommRingCat.of K)))
      (hY' : IsDeligneMumford Y'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
      (g : StackOver.Hom Y' Y),
      representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
      ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
        (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
        let gF := stackFiniteLocallyFree_pullback g.left F
        have hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (gF.pullback x).rank t = r :=
          fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
        ∀ γ : rationalChowGroup Y.X m,
          cast (congrArg (rationalChowGroup Y'.X)
              (by omega : m + (r : ℤ) - 1 - (e : ℤ) + ((0 : ℕ) : ℤ) =
                m + ((0 : ℕ) : ℤ) + (r : ℤ) - 1 - (e : ℤ)))
            (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim
              (m + (r : ℤ) - 1 - (e : ℤ)) (S e m γ)) =
          (segreOperationsDMStacks Y' hY' gF r hgF).1 e (m + ((0 : ℕ) : ℤ))
            (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ) := by
  rcases r with _ | r'
  · -- Rank zero: both Segre operations are the zero map, and flat pullback is linear.
    intro S Y' hY' g hgOpen
    obtain ⟨hgFlat, hgDim⟩ := representableOpenImmersion_flat_pure_zero g.left hgOpen
    refine ⟨hgFlat, hgDim, ?_⟩
    intro gF hgF γ
    have castZero : ∀ {X : StackInGroupoids.{u}} {i j : ℤ} (h : i = j),
        cast (congrArg (rationalChowGroup X) h) (0 : rationalChowGroup X i) =
          (0 : rationalChowGroup X j) := by
      intro X i j h
      subst h
      rfl
    have hl : S e m γ = 0 := rfl
    have hr : (segreOperationsDMStacks Y' hY' gF 0 hgF).1 e (m + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ) = 0 := rfl
    rw [hl, map_zero, hr]
    exact castZero (by omega)
  · -- Rank r' + 1: delegated to the positive-rank helper (split to keep each
    -- kernel check inside budget).
    intro S Y' hY' g hgOpen
    exact segreOperations_openImmersionPullback_succ Y hY F r' hF m e Y' hY' g hgOpen

end HodgeAtoms.Stack
