module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.RingTheory.Ideal.NatInt

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry

universe u₁ u₂

set_option cleanup.letToHave false in
/-- The stable-map virtual fundamental class specification together with its expected Chow degree. -/
def StableMapVirtualClassWithDegree
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X) : Prop :=
  let _ : Sort u₁ := PUnit.{u₁}
  let _ : Sort u₂ := PUnit.{u₂}
  IsVirtualFundamentalClass Y n β z


end HodgeAtoms.Stack
