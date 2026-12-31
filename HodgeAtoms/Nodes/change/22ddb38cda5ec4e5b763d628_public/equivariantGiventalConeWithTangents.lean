module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360
public import HodgeAtoms.Nodes.change.«22ddb38cda5ec4e5b763d628».potential_graph_tangent

@[expose] public noncomputable section

open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop

namespace HodgeAtoms

/-- The nonnegative powers of `z` are not truncated in the negative Laurent completion. -/
theorem laurentLevel_natCast (k : ℕ) : laurentLevel k = 0 := by
  simp [laurentLevel]

/-- The `T`-equivariant Givental cone of a target `Y` together with its tangent spaces. The first
component is the cone of `equivariantGiventalCone`, the second sends a point of the cone to the
space of tangent vectors there: the loops `y` whose residue pairing with each insertion is the
derivative, in the direction of the nonnegative part of `y`, of the corresponding first derivative
of the descendant potential. -/
@[blueprint "change.22ddb38cda5ec4e5b763d628"]
def equivariantGiventalConeWithTangents {M β : Type} [AddCommMonoid M] [DecidableEq M]
    [Finset.HasAntidiagonal M]
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (N : ℕ) [ChartedSpace (Fin N → ℂ) Y] (hY : BorelStageComplexManifolds Y N)
    (degM : M →+ ℤ) (energy : M →+ ℝ)
    (numerical : β → M) (represented : ℕ → β → Prop) (classes : ℕ → M → Finset β)
    (support : ∀ n d c, c ∈ classes n d ↔ represented n c ∧ numerical c = d)
    (stages : ∀ n d s, FiniteBorelDescendantStage (classes n d) n s (2 * s)
      (borelApproximation Y s) (borelApproximation PUnit s))
    (co : DescendantCoordinates (BorelPiece Y)) :
    let correlate := fun n d =>
      tequivariantGromovWittenDescendantTheory d (classes n d) numerical (represented n)
        (support n d) Y (stages n d)
    (∀ n d γ k, ∃ bound,
      (fun {Bounded Compatible : Prop} (_ : Bounded → Compatible → _) => Bounded ∧ Compatible)
        (correlate n d γ k bound)) →
    ConeWithTangents co degM energy laurentLevel := by
  intro correlate conditions
  exact potentialGraphWithTangents (V := BorelPiece Y) (U := BorelPiece PUnit.{1})
    (borelPoincarePairing N hY) (-(2 * N)) (borelPoincarePairing_shiftsDegree N hY) co degM energy
    laurentLevel laurentLevel_natCast (GradedMonoid.GOne.one : BorelPiece Y 0)
    (tequivariantDescendantPotential Y numerical represented classes support stages
      (fun a => DirectSum.lof ℂ ℕ (BorelPiece Y) (co.deg a) (co.cls a)) co.power
      (fun a => decide (co.deg a % 2 = 1))
      (fun a q h => DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact h rfl))
      conditions)


end HodgeAtoms
