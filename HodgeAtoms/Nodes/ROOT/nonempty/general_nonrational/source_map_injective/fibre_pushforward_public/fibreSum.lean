module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication

@[expose] public section

open Finset TauCeti

namespace HodgeAtoms.SourceMapInjective

/-- The sum of a function over the fibre of `p` above `α`. -/
noncomputable def fibreSum {H G K : Type*} [AddCommMonoid K] (p : H → G) (f : H → K) (α : G) : K :=
  ∑ᶠ β ∈ {β | p β = α}, f β









end HodgeAtoms.SourceMapInjective
