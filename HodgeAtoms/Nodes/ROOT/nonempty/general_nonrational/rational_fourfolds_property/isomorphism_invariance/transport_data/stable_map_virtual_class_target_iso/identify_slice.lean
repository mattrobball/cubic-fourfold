module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology.Singular

/-- A class computed on fixed maps that witness the universal square is the
canonical virtual class, for every choice of smooth relative dimension. -/
theorem virtualFundamentalClass_eq_of_universal_slice
    (Y : SmoothProjectiveComplexVariety) (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B) (q : StackInGroupoids.Hom C B)
    (H : ∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom
      (stableMapDMRealization Y n β).X D → StackInGroupoids.Hom E D → Prop,
      Q p q → stableMapUniversalSquareWith Y n β (some Q))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X)
    (hz : IsVirtualFundamentalClassOnSlice Y d n β (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) z) :
    virtualFundamentalClass Y n β = z := by
  apply virtualFundamentalClass_eq_of_spec Y d n β z
  rw [StableMapVirtualClassWithDegree_eq, isVirtualFundamentalClass_iff_of_dimension Y d n β z]
  apply H
  exact hz

end HodgeAtoms.Stack
