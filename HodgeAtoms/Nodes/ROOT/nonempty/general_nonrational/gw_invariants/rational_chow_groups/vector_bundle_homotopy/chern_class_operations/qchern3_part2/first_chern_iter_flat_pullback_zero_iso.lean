module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_iter_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Iterated first Chern cap commutes with flat pullback of relative dimension zero
after identification with an isomorphic pullback line and reindexing the degree. -/
@[blueprint "first_chern_iter_flat_pullback_zero_iso"]
theorem firstChernIterFlatPullback_zero_of_iso
    {K : Type u} [Field K] (Y Y' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (hzero : IsPureRelativeDimensionDMStacks g.left 0)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    (L' : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y'.X.toSchPseudofunctor) L']
    (e : rationalSectionPullbackTarget g.left hY'.1 hY.1 L ≅ L')
    (j : ℕ) (m m' : ℤ) (hm : m = m') (δ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y'.X)
        (by omega : m - (j : ℤ) + ((0 : ℕ) : ℤ) = m' - (j : ℤ)))
      (rationalChowFlatPullback hY' hY g hg 0 hzero (m - (j : ℤ))
        (firstChernChowOperationIter Y hY L j m δ)) =
    firstChernChowOperationIter Y' hY' L' j m'
      (cast (congrArg (rationalChowGroup Y'.X) (by omega : m + ((0 : ℕ) : ℤ) = m'))
        (rationalChowFlatPullback hY' hY g hg 0 hzero m δ)) := by
  subst m'
  let gL := rationalSectionPullbackTarget g.left hY'.1 hY.1 L
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y'.X.toSchPseudofunctor) gL :=
    isInvertible_rationalSectionPullbackTarget g.left hY'.1 hY.1 L
      (inferInstanceAs (TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor) L))
  have hcomm := firstChernIterFlatPullback Y hY Y' hY' g hg 0 hzero L j m δ
  have hcap := DFunLike.congr_fun
    (firstChernChowOperationIter_iso_congr Y' hY' gL L' e j (m + ((0 : ℕ) : ℤ)))
    (rationalChowFlatPullback hY' hY g hg 0 hzero m δ)
  have hcast : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y'.X a),
      cast (congrArg (rationalChowGroup Y'.X) (congrArg (· - (j : ℤ)) h))
          (firstChernChowOperationIter Y' hY' L' j a x) =
        firstChernChowOperationIter Y' hY' L' j b
          (cast (congrArg (rationalChowGroup Y'.X) h) x) := by
    intro a b h x
    cases h
    rfl
  have hzeroShift : m + ((0 : ℕ) : ℤ) = m := by omega
  have h := (congrArg (cast (congrArg (rationalChowGroup Y'.X)
    (congrArg (· - (j : ℤ)) hzeroShift))) (hcomm.trans hcap)).trans (hcast hzeroShift _)
  simpa only [cast_cast] using h

end HodgeAtoms.Stack
