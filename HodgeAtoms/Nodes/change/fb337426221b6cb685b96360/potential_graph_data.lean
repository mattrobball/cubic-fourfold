module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.potential_graph

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

/-- A graph in a polarized loop space over the descendant coordinate ring with the data that cut it
out: the projection to the nonnegative half, the shifted universal coordinate, the pairings with the
basis insertions of the nonnegative half, and the coefficients of the differential. -/
@[blueprint "polarized_graph_data"]
structure PolarizedGraphData {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (U : ℕ → Type) [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] (co : DescendantCoordinates V)
    {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ) where
  /-- The projection of the loop space to its nonnegative half along its negative half. -/
  positive : descendantLoopModule co degM energy level →ₗ[ℂ]
    descendantLoopModule co degM energy level
  /-- The shifted universal coordinate `z · 1 + t(z)`. -/
  shiftedCoordinate : descendantLoopModule co degM energy level
  /-- The pairing `Ω(φ_a z^(k_a), ·)` with each basis insertion. -/
  pairing : {a : ℕ // 0 < a} → descendantLoopModule co degM energy level →ₗ[ℂ]
    descendantCoordinateRing U co degM energy
  /-- The coefficients of the values of the differential at the basis insertions. -/
  differential : {a : ℕ // 0 < a} → M → ({a : ℕ // 0 < a} →₀ ℕ) → ⨁ j, U j
  /-- The graph. -/
  graph : Set (descendantLoopModule co degM energy level)

variable {V U : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
  (B : (⨁ j, V j) →ₗ[ℂ] (⨁ j, V j) →ₗ[ℂ] (⨁ j, U j)) (c : ℤ)
  (hB : EquivariantLoop.BilinearShiftsDegree B c)
  (co : DescendantCoordinates V)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)

/-- The graph of the differential of a formal potential in the dilaton-shifted descendant
coordinates, with the polarization, the shifted universal coordinate, the pairings and the
differential that cut it out. -/
@[blueprint "potential_graph_data"]
def potentialGraphData (one : V 0) (F : M → ({a : ℕ // 0 < a} →₀ ℕ) → ⨁ j, U j) :
    PolarizedGraphData U co degM energy level where
  positive := positivePart _ _ _ _ _ _
  shiftedCoordinate := dilatonShift co degM energy level one +
    universalDisplacement co degM energy level
  pairing := residueAgainst B c hB co degM energy level
  differential a m := coordinateLeftDerivative (fun b => (co.deg b : ℤ)) a (F m)
  graph := potentialGraph B c hB co degM energy level one F

end HodgeAtoms.FormalLoop
