module

public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient
import all HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api

public section

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι : Type} (degι : ι → ℤ)

/-- On a homogeneous input, read the polynomial coefficient on any
representative of the truncation just above the specified energy. -/
theorem novikovCoefficient_of_mem_piece (m : M) (w : ℤ) :
    let G := FormalLoop.loopDegreePiece
      (piece (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
        (borelBulkFiltration_antitone Y d)) degM degι
    let F := novikovEnergyFiltration Y d energy ι
    let a : Antitone F := novikovEnergyFiltration_antitone Y d energy
    let n := ⌊energy m⌋₊ + 1
    ∀ x : completion G F a, x ∈ piece G F a w → ∀ u : G w,
      ((F n).comap (G w).subtype).mkQ u = proj G F a w n x →
      novikovCoefficient Y d degM energy degι m x = u.val m := by
  intro G F a n x hx u hu
  rw [novikovCoefficient]
  refine (toModule_limitProj_of_mem_piece G F a n _ w x hx).trans ?_
  rw [← hu, Submodule.mkQ_apply, Submodule.liftQ_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply]

/-- On a homogeneous input, read the Laurent coefficient on any
representative of the truncation just above the specified energy. -/
theorem laurentNovikovCoefficient_of_mem_piece (m : M) (w : ℤ) :
    let G := laurentNovikovDegreePiece Y d degM
    let F := laurentNovikovEnergyFiltration Y d energy
    let a : Antitone F := laurentNovikovEnergyFiltration_antitone Y d energy
    let n := ⌊energy m⌋₊ + 1
    ∀ x : completion G F a, x ∈ piece G F a w → ∀ u : G w,
      ((F n).comap (G w).subtype).mkQ u = proj G F a w n x →
      laurentNovikovCoefficient Y d degM energy m x = u.val m := by
  intro G F a n x hx u hu
  rw [laurentNovikovCoefficient]
  refine (toModule_limitProj_of_mem_piece G F a n _ w x hx).trans ?_
  rw [← hu, Submodule.mkQ_apply, Submodule.liftQ_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply]

/-- On a homogeneous input, read the negative coefficient on any
representative of the truncation just above the specified energy. -/
theorem negativeLaurentNovikovCoefficient_of_mem_piece (m : M) (w : ℤ) :
    let G := negativeLaurentNovikovDegreePiece Y d degM
    let F := negativeLaurentNovikovEnergyFiltration Y d energy
    let a : Antitone F := negativeLaurentNovikovEnergyFiltration_antitone Y d energy
    let n := ⌊energy m⌋₊ + 1
    ∀ x : completion G F a, x ∈ piece G F a w → ∀ u : G w,
      ((F n).comap (G w).subtype).mkQ u = proj G F a w n x →
      negativeLaurentNovikovCoefficient Y d degM energy m x = u.val m := by
  intro G F a n x hx u hu
  rw [negativeLaurentNovikovCoefficient]
  refine (toModule_limitProj_of_mem_piece G F a n _ w x hx).trans ?_
  rw [← hu, Submodule.mkQ_apply, Submodule.liftQ_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply]

end HodgeAtoms.EquivariantLoop
