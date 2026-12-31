module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- The virtual class specification can be tested on the universal square using any given
smooth relative dimension of the target. -/
theorem isVirtualFundamentalClass_iff_of_dimension
    (Y : SmoothProjectiveComplexVariety) (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X) :
    IsVirtualFundamentalClass Y n β z ↔
      stableMapUniversalSquareWith Y n β (some (fun {_B _C} p q =>
        IsVirtualFundamentalClassOnSlice Y d n β (stableMapDMRealization Y n β) p q
          (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
          (twoFibreProductComm p q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) z)) := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  have hd_eq : hd.choose = d := by
    let _ : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    exact SmoothOfRelativeDimension.eq_of_nonempty Y.structureMap
  subst d
  rfl

end HodgeAtoms.Stack
