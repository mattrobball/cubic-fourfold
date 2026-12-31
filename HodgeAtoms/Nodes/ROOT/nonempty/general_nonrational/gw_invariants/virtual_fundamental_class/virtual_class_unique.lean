module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique_on_square
import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.paired_slice_witnesses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.slice_comparison

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u₁ u₂

/-- Uniqueness of the Behrend–Fantechi virtual class: for a smooth connected projective complex
variety `Y` of relative dimension `d` over `Spec ℂ`, `n ≥ 0`, and `β ∈ H₂(Y(ℂ), ℤ)`, any two
rational Chow classes `z, z'` of the stable-map stack `M = M_{0,n}(Y, β)` that both satisfy the
specification `StableMapVirtualClassWithDegree` of `expectedDimensionAndChowDegree` (the
zero-section class of the intrinsic relative normal cone of the stable-map obstruction theory,
for every global two-term presentation and every adapted clopen partition, in degree
`d + c₁(T_Y) · β + n - 3`) are equal. -/
@[blueprint "stable_map_virtual_class_unique"]
theorem stableMapVirtualClassWithDegree_unique
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z z' : RationalChowDegreeFamily (stableMapDMRealization Y n β).X)
    (hz : StableMapVirtualClassWithDegree.{u₁, u₂} Y d n β z)
    (hz' : StableMapVirtualClassWithDegree.{u₁, u₂} Y d n β z') :
    z = z' := by
  obtain ⟨B, C, p, p', q, q', h, h', _, ⟨eq⟩⟩ :=
    stableMapVirtualClassWithDegree_iso_squares Y d n β z z' hz hz'
  exact StableMapSliceClauses.eq_of_iso_squares Y d n β p p' q q' eq h h'

/-- The virtual fundamental class `virtualFundamentalClass Y n β` equals every class satisfying
`StableMapVirtualClassWithDegree` for any relative dimension `d` of `Y`, so its value does not
depend on the witnesses picked in its definition. -/
theorem virtualFundamentalClass_eq_of_spec
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X)
    (hz : StableMapVirtualClassWithDegree.{0, 0} Y d n β z) :
    virtualFundamentalClass Y n β = z := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  have hspec := (@expectedDimensionAndChowDegree.{0, 0} Y hd.choose hd.choose_spec n β).choose_spec
  have hdd : hd.choose = d := by
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    exact SmoothOfRelativeDimension.eq_of_nonempty Y.structureMap
  have key : ∀ (d' : ℕ) (inst : SmoothOfRelativeDimension d' Y.structureMap)
      (w : RationalChowDegreeFamily (stableMapDMRealization Y n β).X),
      @StableMapVirtualClassWithDegree.{0, 0} Y d' inst n β w → d' = d → w = z := by
    rintro d' inst w hw rfl
    exact stableMapVirtualClassWithDegree_unique Y d' n β w z hw hz
  exact key _ hd.choose_spec _ hspec hdd

end HodgeAtoms.Stack
