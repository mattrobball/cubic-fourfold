module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api

/-!
# The circuit of a dependent cone of a cobordism
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} (B : K.Cobordism)

/-- The circuit of a π-dependent cone of a cobordism is the only circuit of the cobordism in the
fan over the cell that is contained in the cone. -/
@[blueprint "cobordism_circuit_iff"]
theorem isCircuit_and_le_iff_eq_piCircuit (c : K.Cell) {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hη : η ∈ (B.fan c).cones) (hd : IsPiDependent η) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :
    B.IsCircuit c σ ∧ σ ≤ η ↔ σ = piCircuit η (B.isSimplicial c η hη) hd := by
  have key : B.IsCircuit c σ ∧ σ ≤ η ↔
      Minimal (fun τ => τ.IsFaceOf η ∧ IsPiDependent τ) σ := by
    rw [isCircuit_iff]
    constructor
    · rintro ⟨⟨⟨hσ, hσd⟩, hmin⟩, hle⟩
      refine ⟨⟨(B.fan c).isFaceOf_of_le hη hσ hle, hσd⟩, fun τ hτ hτσ => ?_⟩
      exact hmin ⟨(B.fan c).mem_of_isFaceOf hη hτ.1, hτ.2⟩ hτσ
    · rintro ⟨⟨hσ, hσd⟩, hmin⟩
      refine ⟨⟨⟨(B.fan c).mem_of_isFaceOf hη hσ, hσd⟩, fun τ hτ hτσ => ?_⟩, hσ.le⟩
      exact hmin ⟨(B.fan c).isFaceOf_of_le hη hτ.1 (hτσ.trans hσ.le), hτ.2⟩ hτσ
  rw [key]
  exact ⟨eq_piCircuit _ hd, fun h => h ▸ minimal_piCircuit _ hd⟩

end ConeComplex.Cobordism

end HodgeAtoms
