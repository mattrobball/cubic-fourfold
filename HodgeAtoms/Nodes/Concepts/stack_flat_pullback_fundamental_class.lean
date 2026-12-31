module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stack_smooth_fundamental_rational_class
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import Mathlib.Analysis.Normed.Order.Lattice

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback of a smooth stack's fundamental class is the class of the whole source. -/
@[blueprint "stack_flat_pullback_fundamental_class"]
theorem exists_fundamentalRationalClass_flatPullback
    {K : Type u} [Field K] {X V : StackOver (Spec (CommRingCat.of K))} {d : ℤ} {r : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hV : IsSeparatedDMFiniteType V)
    (smooth : SmoothAlgebraicStackOfDimension X d)
    (π : StackOver.Hom V X) (flat : IsFlatMorphismDMStacks π.left)
    (pure : IsPureRelativeDimensionDMStacks π.left r)
    (C : ClosedSubstack V.X) (full : IsIso (ClosedSubstack.inclusionOver V C).left) :
    ∃ c, IsFundamentalRationalClass X hX d c ∧
      rationalChowFlatPullback hV hX π flat r pure d c =
        closedSubstackFundamentalChowClass V hV C (d + (r : ℤ)) := by
  obtain ⟨c, hc⟩ := exists_fundamentalRationalClass_of_smooth hX smooth
  exact ⟨c, hc, flatPullbackFundamentalClass_of_isIsoClosedSubstack
    hX hV π flat pure C full c hc⟩

end HodgeAtoms.Stack
