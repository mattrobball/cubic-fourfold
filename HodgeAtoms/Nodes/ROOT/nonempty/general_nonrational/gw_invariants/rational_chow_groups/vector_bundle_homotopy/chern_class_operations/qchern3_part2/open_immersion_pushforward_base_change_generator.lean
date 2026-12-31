module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.cycle_pushforward_flat_pullback_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change_generator_canonical

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generator case of flat base change across a two-Cartesian square: for an integral
closed substack `W` of `P` of dimension `k`, the flat pullback along `g` of the proper
pushforward of `[W]` along `p` equals the proper pushforward along `p'` of the flat
pullback of `[W]` along `gp`. This is the coefficient computation of Stacks 02RG
(on cycles) ported to Deligne-Mumford stacks: the inverse-image components of `W`
along `gp` lying over a component of the inverse image of the reduced image of `W`
along `g` contribute, with their generic lengths and the field degrees of their
reduced images, the inverse-image component lengths along `g`; see the sketch. -/
@[blueprint "open_immersion_pushforward_base_change_generator"]
theorem openImmersionPushforwardBaseChange_generator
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
    (k : ℤ)
    (w : {W : IntegralClosedSubstack P //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    (flatPullbackCycleMap hY' hY g hgFlat n hgDim
        (flat_pullback_dimension_over_field K hY' hY g hgFlat n hgDim) k)
      ((cyclePushforward hP hY p hpProper k) (Finsupp.single w 1)) =
    (cyclePushforward hP' hY' p' hpProper' (k + (n : ℤ)))
      ((flatPullbackCycleMap hP' hP gp hgpFlat n hgpDim
        (flat_pullback_dimension_over_field K hP' hP gp hgpFlat n hgpDim) k)
        (Finsupp.single w 1)) := by
  obtain ⟨e, heEquiv, hsnd, hfst⟩ := isTwoCartesian_equiv_twoFibreProduct g p p' gp hsq
  obtain ⟨hQ, hpS, hFflat, hFdim, htrans⟩ :=
    cyclePushforward_flatPullback_equiv_transport Y Y' P P' hY hY' hP hP' g p p' gp n
      hgFlat hgDim hpProper hpProper' hgpFlat hgpDim hsq e heEquiv hsnd hfst
  have hcanon := openImmersionPushforwardBaseChange_generatorCanonical hP hY hY' p hpProper
    g hgFlat n hgDim hFflat hFdim hQ hpS k w
  exact hcanon.trans (htrans k w).symm

end HodgeAtoms.Stack
