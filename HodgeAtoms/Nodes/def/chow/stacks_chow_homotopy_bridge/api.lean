module

public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import all HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms.Chow.StacksHomotopyBridge

universe u

section TauCeti

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] [IsLocallyNoetherian X]

/-- The comparison sends a TauCeti cycle class to the class of the same cycle in Stacks. -/
theorem tauCeti_chowEquiv_mk (n : ℤ) (α : cyclesOfDimension X n) :
    tauCeti_chowEquiv sX n (cycleClass α) =
      QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences
        (Stacks.Chow.fieldChowSituation k) sX n)
        (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq sX n) α) := by
  unfold tauCeti_chowEquiv
  exact ChowGroup.lift_cycleClass _ _ α

end TauCeti

end HodgeAtoms.Chow.StacksHomotopyBridge
