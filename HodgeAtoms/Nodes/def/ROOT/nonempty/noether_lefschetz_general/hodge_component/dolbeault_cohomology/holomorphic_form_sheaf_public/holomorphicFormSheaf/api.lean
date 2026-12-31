module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- The holomorphic form sheaf is the holomorphic section sheaf of the exterior cotangent
bundle. -/
theorem holomorphicFormSheaf_def (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
    holomorphicFormSheaf n p Y = HodgeAtoms.holomorphicSectionSheaf n Y _ _ Z := by
  rfl

end HodgeAtoms

end
