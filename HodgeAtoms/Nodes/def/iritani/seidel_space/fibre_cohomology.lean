module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Int.Range
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

@[expose] public noncomputable section

namespace HodgeAtoms

/-- The character `(t, b) ↦ t b^(-k)` of `T × ℂˣ`, whose coordinates are indexed by `true` for `T`
and `false` for the loop factor. -/
def seidelFibreCharacter (k : ℤ) : (Bool → ℂˣ) →* ℂˣ where
  toFun t := t true * t false ^ (-k)
  map_one' := by simp
  map_mul' s t := by
    simp only [Pi.mul_apply, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _


section










end

section





end

end HodgeAtoms
