module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Topology.PureDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace


@[blueprint "change.f5015560b2ee77e8db7bd771"]
theorem irreducible_pure_dimensional_of_topologicalKrullDim
    (X : Type*) [TopologicalSpace X] (d : ℕ) (hIrred : IrreducibleSpace X)
    (hDim : topologicalKrullDim X = d) : TauCeti.IsPureDimensional d X := by
  rw [TauCeti.isPureDimensional_iff]
  intro Z hZ
  rw [irreducibleComponents_eq_singleton] at hZ
  have hZeq : Z = Set.univ := by simpa using hZ
  subst Z
  have hdim : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X := by
    exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  simpa [hdim] using hDim

