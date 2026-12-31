module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change_cycle_level
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence
import Mathlib.RingTheory.RegularLocalRing.Defs

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Quotient-level flat base change across a two-Cartesian square: the induced
flat pullback on Chow quotients commutes with the induced proper pushforward. -/
@[blueprint "open_immersion_pushforward_base_change_quotient_level"]
theorem openImmersionPushforwardBaseChange_quotientLevel
    {K : Type u} [Field K]
    (Y Y' P P' : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (hP' : IsDeligneMumford P'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P')
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (gp : StackOver.Hom P' P)
    (n : ℕ)
    (hgFlat : IsFlatMorphismDMStacks g.left)
    (hgDim : IsPureRelativeDimensionDMStacks g.left n)
    (hpProper : IsProperMorphismDMStacks hP hY p)
    (hpProper' : IsProperMorphismDMStacks hP' hY' p')
    (hgpFlat : IsFlatMorphismDMStacks gp.left)
    (hgpDim : IsPureRelativeDimensionDMStacks gp.left n)
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left)
    (k : ℤ) :
    (FlatPullback K hY' hY g hgFlat n hgDim k).comp
      ((rationalEquivalenceSubspace K P hP k).mapQ
        (rationalEquivalenceSubspace K Y hY k)
        (cyclePushforward hP hY p hpProper k)
        (Submodule.map_le_iff_le_comap.mp
          (cyclePushforward_preservesRationalEquivalence K k hP hY p hpProper))) =
    ((rationalEquivalenceSubspace K P' hP' (k + (n : ℤ))).mapQ
        (rationalEquivalenceSubspace K Y' hY' (k + (n : ℤ)))
        (cyclePushforward hP' hY' p' hpProper' (k + (n : ℤ)))
        (Submodule.map_le_iff_le_comap.mp
          (cyclePushforward_preservesRationalEquivalence K (k + (n : ℤ)) hP' hY' p' hpProper'))).comp
      (FlatPullback K hP' hP gp hgpFlat n hgpDim k) := by
  have hcycles := openImmersionPushforwardBaseChange_cycleLevel
    Y Y' P P' hY hY' hP hP' g p p' gp n hgFlat hgDim hpProper hpProper'
    hgpFlat hgpDim hsq k
  have hquot : (FlatPullback K hY' hY g hgFlat n hgDim k).comp
      ((rationalEquivalenceSubspace K P hP k).mapQ
        (rationalEquivalenceSubspace K Y hY k)
        (cyclePushforward hP hY p hpProper k)
        (Submodule.map_le_iff_le_comap.mp
          (cyclePushforward_preservesRationalEquivalence K k hP hY p hpProper))) =
    ((rationalEquivalenceSubspace K P' hP' (k + (n : ℤ))).mapQ
        (rationalEquivalenceSubspace K Y' hY' (k + (n : ℤ)))
        (cyclePushforward hP' hY' p' hpProper' (k + (n : ℤ)))
        (Submodule.map_le_iff_le_comap.mp
          (cyclePushforward_preservesRationalEquivalence K (k + (n : ℤ)) hP' hY' p' hpProper'))).comp
      (FlatPullback K hP' hP gp hgpFlat n hgpDim k) := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (rationalEquivalenceSubspace K P hP k).mkQ_surjective x
    simp only [LinearMap.comp_apply, FlatPullback_mkQ]
    exact congrArg _ (LinearMap.congr_fun hcycles z)
  exact hquot

end HodgeAtoms.Stack
