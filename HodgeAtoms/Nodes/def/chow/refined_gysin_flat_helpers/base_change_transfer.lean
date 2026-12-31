module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flatness and pure relative dimension transfer across a 2-Cartesian square when the map
opposite the map to be transferred is flat of pure relative dimension `n`. -/
theorem isFlat_and_pure_of_isTwoCartesian_left {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) {n : ℕ}
    (hf : IsFlatMorphismDMStacks right) (hn : IsPureRelativeDimensionDMStacks right n) :
    IsFlatMorphismDMStacks left ∧ IsPureRelativeDimensionDMStacks left n := by
  obtain ⟨sq, hapex, hfst, hsnd⟩ := h
  obtain ⟨h1, h2, h3, apex, fst, snd, comm, he⟩ := sq
  change apex = A.toSchPseudofunctor at hapex
  subst hapex
  cases eq_of_heq hfst
  cases eq_of_heq hsnd
  exact twoCartesianSquare_snd_flat_pure
    ⟨h1, h2, h3, _, fst, snd, comm, he⟩ hf hn

end HodgeAtoms.Stack
