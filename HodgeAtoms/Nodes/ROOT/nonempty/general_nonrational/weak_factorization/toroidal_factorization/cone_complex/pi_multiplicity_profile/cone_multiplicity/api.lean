module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity

/-!
# API for the multiplicity of a cone
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]

/-- The multiplicity of a cone as a relative index. -/
theorem coneMultiplicity_def (i : N →+ V) (σ : PointedCone ℝ V) :
    coneMultiplicity i σ =
      (AddSubgroup.closure {n : N | ∃ ρ : ToricRay σ, IsPrimitiveGenerator i ρ n}).relIndex
        ((Submodule.span ℝ (σ : Set V)).toAddSubgroup.comap i) := by rfl

/-- The zero cone has multiplicity one. -/
theorem coneMultiplicity_bot {i : N →+ V} (hi : Function.Injective i) :
    coneMultiplicity i (⊥ : PointedCone ℝ V) = 1 := by
  have h : (Submodule.span ℝ ((⊥ : PointedCone ℝ V) : Set V)).toAddSubgroup.comap i = ⊥ := by
    ext n
    simp [map_eq_zero_iff i hi]
  rw [coneMultiplicity_def, h, AddSubgroup.relIndex_bot_right]

end HodgeAtoms
