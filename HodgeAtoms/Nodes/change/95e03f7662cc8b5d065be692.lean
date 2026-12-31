module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b»

public noncomputable section

namespace HodgeAtoms

/-- Form the genus-zero descendant potential of a compatible rank-one Borel system. -/
@[blueprint "change.95e03f7662cc8b5d065be692"]
def tequivariantDescendantPotential
    {D I β : Type*} [Zero D] [DecidableEq D] [LinearOrder I]
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (numerical : β → D) (represented : ℕ → β → Prop)
    (classes : ℕ → D → Finset β)
    (support : ∀ n d c, c ∈ classes n d ↔ represented n c ∧ numerical c = d)
    (stages : ∀ n d s, FiniteBorelDescendantStage (classes n d) n s (2 * s)
      (borelApproximation Y s) (borelApproximation PUnit s))
    (insertion : I → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y j)))
    (power : I → ℕ) (odd : I → Bool)
    (_parity : ∀ i q, odd i ≠ decide (q % 2 = 1) → insertion i q = 0) :
    let correlate := fun n d =>
      tequivariantGromovWittenDescendantTheory d (classes n d) numerical (represented n)
        (support n d) Y (stages n d)
    (∀ n d γ k, ∃ bound,
      (fun {Bounded Compatible : Prop} (_ : Bounded → Compatible → _) => Bounded ∧ Compatible)
        (correlate n d γ k bound)) →
    D → (I →₀ ℕ) → DirectSum ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit q)) := by
  intro correlate conditions d m
  letI : Module ℚ (DirectSum ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit q))) :=
    Module.restrictScalars ℚ ℂ _
  exact descendantBulkCoefficient odd m fun ordered =>
    if d = 0 ∧ ordered.length < 3 then 0
    else
      let γ := fun i => insertion (ordered.get i)
      let k := fun i => power (ordered.get i)
      let h := conditions ordered.length d γ k
      let proofs := h.choose_spec
      (-1 : ℚ) ^ (ordered.map power).sum •
        correlate ordered.length d γ k h.choose proofs.1 proofs.2

end HodgeAtoms
