module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The second projection of the canonical 2-fibre product is proper when the
first map is proper: it is the base change of `p` along `g`. This is a missing
lemma for the transport child
`cyclePushforward_flatPullback_equiv_transport`; see its node. -/
@[blueprint "two_fibre_product_snd_is_proper"]
theorem twoFibreProductSnd_isProper_of_isTwoCartesian
    {K : Type u} [Field K]
    {Y Y' P : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P)
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y)
    (hQ : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp : IsProperMorphismDMStacks hP hY p) :
    IsProperMorphismDMStacks hQ hY' (StackOver.twoFibreProductSnd p g) := by
  exact pullback_proper p g hP hY hY' hp

end HodgeAtoms.Stack
