module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_expression_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_tautological_line

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Segre operations commute with flat pullback of pure relative dimension: positive rank. -/
private theorem segreOperations_flatPullback_succ
    {K : Type u} [Field K] (Y Y' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (n : ℕ)
    (hg : IsFlatMorphismDMStacks g.left) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (F : StackFiniteLocallyFreeModule Y.X) (r' : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r' + 1)
    (hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback g.left F).pullback x).rank t = r' + 1)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y'.X)
        (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ) + (n : ℤ) =
          m + (n : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (e : ℤ)))
      (rationalChowFlatPullback hY' hY g hg n hgn _
        ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 e m γ)) =
    (segreOperationsDMStacks Y' hY' (stackFiniteLocallyFree_pullback g.left F) (r' + 1) hgF).1 e
      (m + (n : ℤ)) (rationalChowFlatPullback hY' hY g hg n hgn m γ) := by
  obtain ⟨P, hP, p, hp, hpf, hpd, L, hL, ⟨hPe, hpe, hLe⟩, hS⟩ := exists_segreModel Y hY F r' hF
  obtain ⟨P', hP', p', hp', hpf', hpd', L', hL', ⟨hPe', hpe', hLe'⟩, hS'⟩ :=
    exists_segreModel Y' hY' (stackFiniteLocallyFree_pullback g.left F) r' hgF
  rw [hS, hS']
  exact segreExpression_flatPullback hY hY' hP hP' g p p' n r' hg hgn hp hp' hpf hpd hpf' hpd' L L'
    (projectiveBundlePullbackSections_tautologicalLine hY.1 hY'.1 g F hF
      P P' p p' hP.1 hP'.1 L L' ⟨hPe, hPe', hpe, hpe', hLe, hLe'⟩)
    m e (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) γ

/-- Segre operations commute with flat pullback of pure relative dimension `n`. -/
@[blueprint "segre_operations_flat_pullback"]
theorem segreOperations_flatPullback
    {K : Type u} [Field K] (Y Y' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (n : ℕ)
    (hg : IsFlatMorphismDMStacks g.left) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback g.left F).pullback x).rank t = r)
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y'.X)
        (by omega : m + (r : ℤ) - 1 - (e : ℤ) + (n : ℤ) = m + (n : ℤ) + (r : ℤ) - 1 - (e : ℤ)))
      (rationalChowFlatPullback hY' hY g hg n hgn _
        ((segreOperationsDMStacks Y hY F r hF).1 e m γ)) =
    (segreOperationsDMStacks Y' hY' (stackFiniteLocallyFree_pullback g.left F) r hgF).1 e
      (m + (n : ℤ)) (rationalChowFlatPullback hY' hY g hg n hgn m γ) := by
  rcases r with _ | r'
  · have castZero : ∀ {i j : ℤ} (h : i = j),
        cast (congrArg (rationalChowGroup Y'.X) h) (0 : rationalChowGroup Y'.X i) = 0 := by
      intro i j h
      subst h
      rfl
    have hl : (segreOperationsDMStacks Y hY F 0 hF).1 e m γ = 0 := rfl
    have hr : (segreOperationsDMStacks Y' hY' (stackFiniteLocallyFree_pullback g.left F) 0 hgF).1 e
        (m + (n : ℤ)) (rationalChowFlatPullback hY' hY g hg n hgn m γ) = 0 := rfl
    rw [hl, map_zero, hr]
    exact castZero (by omega)
  · exact segreOperations_flatPullback_succ Y Y' hY hY' g n hg hgn F r' hF hgF m e γ

end HodgeAtoms.Stack
