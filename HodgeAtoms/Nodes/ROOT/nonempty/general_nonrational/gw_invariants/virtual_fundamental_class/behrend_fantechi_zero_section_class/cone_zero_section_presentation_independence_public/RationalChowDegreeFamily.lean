module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

universe u

/-- A finite-support family of rational Chow classes on `X`, indexed by integral degree. -/
@[blueprint "HodgeAtoms.Stack.RationalChowDegreeFamily"]
public structure RationalChowDegreeFamily (X : StackInGroupoids.{u}) where
  /-- The rational Chow classes in their respective degrees. -/
  classes : Π₀ k : ℤ, rationalChowGroup X k

end HodgeAtoms.Stack

@[expose] public noncomputable section


namespace HodgeAtoms.Stack

universe u






section







end



section





end

end HodgeAtoms.Stack
