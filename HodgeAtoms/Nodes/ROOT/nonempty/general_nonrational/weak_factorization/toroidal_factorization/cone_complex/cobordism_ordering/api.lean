module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering

/-!
# API for the circuit ordering of a cobordism

The unfolding equations of the ordering notions: copies of a global circuit, its closed
star and star fan, the remaining family and its fan, the cut and its boundary.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- The unfolding of being a copy of a global circuit. -/
theorem isOrderingCircuitCopy_iff {x : OrderingCircuit B} {c : K.Cell}
    {τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} :
    IsOrderingCircuitCopy B x c τ ↔ IsCircuit B c τ ∧
      ∃ (hτ : τ ∈ (B.fan c).cones) (hx : x.2.1 ∈ (B.fan x.1).cones),
        (⟨c, τ, hτ⟩ : B.CellCone).toGlobal = (⟨x.1, x.2.1, hx⟩ : B.CellCone).toGlobal := by
  rfl

/-- The unfolding of membership in the closed star of a global circuit. -/
theorem mem_orderingStar {x : OrderingCircuit B} {c : K.Cell}
    {ρ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} :
    ρ ∈ OrderingStar B x c ↔ ∃ γ ∈ (B.fan c).cones,
      (∃ σ, IsOrderingCircuitCopy B x c σ ∧ σ.IsFaceOf γ) ∧ ρ.IsFaceOf γ := by
  rfl

/-- The cones of the closed-star fan are the closed star. -/
theorem orderingStarFan_cones {x : OrderingCircuit B} {c : K.Cell} :
    (OrderingStarFan B x c).cones = OrderingStar B x c :=
  by rfl

/-- The closed-star fan uses the ambient fan's lattice. -/
theorem orderingStarFan_lattice {x : OrderingCircuit B} {c : K.Cell} :
    (OrderingStarFan B x c).lattice = (B.fan c).lattice :=
  by rfl

/-- The unfolding of the projected star boundary in a direction. -/
theorem orderingStarBoundary_eq {x : OrderingCircuit B} {c : K.Cell}
    {w : (K.rays c → ℝ) × ℝ} :
    OrderingStarBoundary B x c w =
      (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
        fanBoundaryCones (OrderingStarFan B x c) w := by
  rfl

/-- The unfolding of the remaining family at a stage. -/
theorem orderingRemaining_eq {m : ℕ} {σ : Fin m → OrderingCircuit B}
    {k : Fin (m + 1)} {c : K.Cell} :
    OrderingRemaining B σ k c =
      fanBoundaryCones (B.fan c) (0, 1) ∪
        {γ | ∃ j : Fin m, k.val ≤ j.val ∧ γ ∈ OrderingStar B (σ j) c} := by
  rfl

/-- The cones of the remaining fan are the remaining family. -/
theorem orderingRemainingFan_cones {m : ℕ} {σ : Fin m → OrderingCircuit B}
    {k : Fin (m + 1)} {c : K.Cell} :
    (OrderingRemainingFan B σ k c).cones = OrderingRemaining B σ k c :=
  by rfl

/-- The unfolding of the cut boundary at a stage. -/
theorem orderingCutBoundary_eq {m : ℕ} {σ : Fin m → OrderingCircuit B}
    {k : Fin (m + 1)} {c : K.Cell} :
    OrderingCutBoundary B σ k c =
      fanBoundaryCones (OrderingRemainingFan B σ k c) (0, -1) := by
  rfl

/-- The unfolding of the projected cut at a stage. -/
theorem orderingCut_eq {m : ℕ} {σ : Fin m → OrderingCircuit B}
    {k : Fin (m + 1)} {c : K.Cell} :
    OrderingCut B σ k c =
      (fun γ => γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
        OrderingCutBoundary B σ k c := by
  rfl

end ConeComplex.Cobordism

end HodgeAtoms
