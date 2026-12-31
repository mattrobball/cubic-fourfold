module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change_generator

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Cycle-level flat base change across a two-Cartesian square: the flat
pullback on rational cycles commutes with proper cycle pushforward. -/
@[blueprint "open_immersion_pushforward_base_change_cycle_level"]
theorem openImmersionPushforwardBaseChange_cycleLevel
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
    (flatPullbackCycleMap hY' hY g hgFlat n hgDim
        (flat_pullback_dimension_over_field K hY' hY g hgFlat n hgDim) k).comp
      (cyclePushforward hP hY p hpProper k) =
    (cyclePushforward hP' hY' p' hpProper' (k + (n : ℤ))).comp
      (flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
        (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) k) := by
  apply Finsupp.lhom_ext
  intro w c
  simp only [LinearMap.comp_apply]
  have hs : Finsupp.single w c = c • Finsupp.single w (1 : ℚ) := by
    simp
  rw [hs]
  simp only [map_smul]
  exact congrArg (c • ·)
    (openImmersionPushforwardBaseChange_generator Y Y' P P' hY hY' hP hP' g p p' gp n
      hgFlat hgDim hpProper hpProper' hgpFlat hgpDim hsq k w)

end HodgeAtoms.Stack
