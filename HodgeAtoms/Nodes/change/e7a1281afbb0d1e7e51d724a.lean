module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

@[expose] public section

namespace HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

/-- A ring with a specified internal grading and a specified decreasing multiplicative filtration
by homogeneous ideals, complete and separated on each homogeneous degree for the induced filtration. -/
@[blueprint "change.e7a1281afbb0d1e7e51d724a"]
def completeSeparatedFilteredGradedRing
    {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    (A : Type*) [Ring A] (grading : ι → Submodule ℤ A) [GradedRing grading]
    (F : ℕ → Ideal A) : Prop :=
  F 0 = ⊤ ∧
  Antitone F ∧
  (∀ i j, F i * F j ≤ F (i + j)) ∧
  (∀ n, Ideal.IsHomogeneous grading (F n)) ∧
  ∀ d, TauCeti.IsCompleteFiltration
    (fun n => (Submodule.restrictScalars ℤ (F n : Submodule A A)).comap (grading d).subtype)

end HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing
