module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Composite
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Fibres.Dimension
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a flat morphism `h` of pure relative dimension `s` between schemes locally of finite
type over a field `K`, the local topological Krull dimension at a point of the source is the
local dimension at its image plus `s`. This is Stacks Project, Lemma 02JS (equality when the
first morphism is flat), the fibre over the field contributing nothing and the fibre of `h`
being pure of dimension `s`. -/
@[blueprint "flat_pure_dimension_formula"]
theorem topologicalKrullDimAt_eq_add_of_flat_pure {K : Type u} [Field K]
    {UZ ZV : Scheme.{u}} {s : ℕ} (h : UZ ⟶ ZV) (g : ZV ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType h] [LocallyOfFiniteType g] [Flat h]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension s h] (x : UZ) :
    Stacks.topologicalKrullDimAt UZ x =
      Stacks.topologicalKrullDimAt ZV (h x) + ((s : ℕ∞) : WithBot ℕ∞) := by
  have h1 := Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt
    h g x (Flat.stalkMap h x)
  rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_field (h ≫ g) x,
    Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_field g (h x)] at h1
  have h2 : Stacks.topologicalKrullDimAt (h.fiber (h x)) (h.asFiber x) =
      ((s : ℕ∞) : WithBot ℕ∞) := by
    let : (h.fiber (h x)).Over (Spec (CommRingCat.of (ZV.residueField (h x)))) :=
      h.fiberOverSpecResidueField (h x)
    have : LocallyOfFiniteType ((h.fiber (h x)) ↘ Spec (CommRingCat.of (ZV.residueField (h x)))) :=
      inferInstanceAs (LocallyOfFiniteType (h.fiberToSpecResidueField (h x)))
    have hP : TauCeti.IsPureDimensional s (h.fiber (h x)) :=
      TauCeti.AlgebraicGeometry.PureRelativeDimension.isPureDimensional_fiber h (h x)
    have hT := TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional
      (ZV.residueField (h x)) hP (h.asFiber x)
    rw [TauCeti.topologicalKrullDimAt_eq_iInf] at hT
    rw [← Stacks.krullDimAt_eq_topologicalKrullDimAt]
    exact hT
  rw [h1, h2, add_comm]

end HodgeAtoms.Stack
