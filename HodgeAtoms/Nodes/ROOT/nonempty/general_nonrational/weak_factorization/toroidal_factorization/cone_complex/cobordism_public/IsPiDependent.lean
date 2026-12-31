module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism

/-!
# Polyhedral cobordisms over a regular cone complex

A (simplicial) cobordism over a regular cone complex `K` gives, for each cell `c`, a finite
rational simplicial fan in `(K.rays c → ℝ) × ℝ` with lattice `(K.rays c → ℤ) × ℤ`. Its support
projects onto the positive orthant of the cell with fibers closed bounded segments, the fans are
compatible with the faces of `K`, and the lower and upper boundary cones form subfans whose
projections are subdivisions of `K` (Morelli; Wlodarczyk, Definition 10.4.2).
-/

public section

namespace HodgeAtoms

open Filter Topology TauCeti.Toric

universe u




/-- A cone in `E × ℝ` is dependent if the projection to `E` is not injective on it. -/
def IsPiDependent {E : Type*} [AddCommGroup E] [Module ℝ E] (σ : PointedCone ℝ (E × ℝ)) : Prop :=
  ¬ Set.InjOn Prod.fst (σ : Set (E × ℝ))

/-- A cone over a cell is an independent π-nonsingular cone if the projection is injective on it
and its image is a regular cone. -/
def ConeComplex.IsPiNonsingularCone (K : ConeComplex.{u}) (c : K.Cell)
    (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) : Prop :=
  ¬ IsPiDependent σ ∧
    IsRegularCone (K.cellLattice c) (σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} (B : K.Cobordism)

/-- A circuit is a minimal dependent cone of the cobordism. -/
def IsCircuit (c : K.Cell) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) : Prop :=
  Minimal (fun τ => τ ∈ (B.fan c).cones ∧ IsPiDependent τ) σ

/-- A cobordism is π-nonsingular if all its independent cones are π-nonsingular. -/
def IsPiNonsingular : Prop :=
  ∀ c, ∀ σ ∈ (B.fan c).cones, ¬ IsPiDependent σ → K.IsPiNonsingularCone c σ


end ConeComplex.Cobordism

end HodgeAtoms
