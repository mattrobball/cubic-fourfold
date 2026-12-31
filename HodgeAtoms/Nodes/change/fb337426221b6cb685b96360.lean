module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.potential_graph
public import HodgeAtoms.Nodes.change.«95e03f7662cc8b5d065be692»
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_public.borelPoincarePairing_shiftsDegree
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.formal_loop_module_public.laurentLevel

@[expose] public noncomputable section

open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop

namespace HodgeAtoms

/-- The graded pieces of `H_T^*(Y; ℂ)`. -/
abbrev BorelPiece (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (k : ℕ) : Type := borelCohomology (ModuleCat.of ℂ ℂ) Y k

/-- The `T`-equivariant Givental cone of a target `Y`: the graph of the differential of the
genus-zero equivariant descendant potential in the dilaton-shifted descendant coordinates, in the
loop space of `H_T^*(Y; ℂ)` over the descendant coordinate ring. The loop space carries the residue
form of the equivariant Poincaré pairing and the polarization by powers of `z`; its negative half
is completed in `z⁻¹`, since equivariant descendant correlators can be nonzero for infinitely many
powers of `z⁻¹` at one curve class. -/
@[blueprint "change.fb337426221b6cb685b96360"]
def equivariantGiventalCone {M β : Type} [AddCommMonoid M] [DecidableEq M]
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
    Set (descendantLoopModule co degM energy laurentLevel) := by
  intro correlate conditions
  exact potentialGraph (V := BorelPiece Y) (U := BorelPiece PUnit.{1}) (borelPoincarePairing N hY)
    (-(2 * N)) (borelPoincarePairing_shiftsDegree N hY) co degM energy laurentLevel
    (GradedMonoid.GOne.one : BorelPiece Y 0)
    (tequivariantDescendantPotential Y numerical represented classes support stages
      (fun a => DirectSum.lof ℂ ℕ (BorelPiece Y) (co.deg a) (co.cls a)) co.power
      (fun a => decide (co.deg a % 2 = 1))
      (fun a q h => DirectSum.of_eq_of_ne _ _ _ (by rintro rfl; exact h rfl))
      conditions)

end HodgeAtoms
