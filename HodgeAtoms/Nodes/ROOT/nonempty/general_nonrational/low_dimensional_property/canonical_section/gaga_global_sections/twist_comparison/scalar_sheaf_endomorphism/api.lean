module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.scalar_sheaf_endomorphism

public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- The scalar endomorphism induced by `z` acts on a section over `U` as multiplication
by the restriction of `ρ z` to `U`. -/
theorem scalarSheafEndomorphism_hom_app_apply (X₀ : TopCat.{0})
    (R₀ : Sheaf (Opens.grothendieckTopology X₀) RingCat.{0}) (U₀ : (Opens X₀)ᵒᵖ)
    (iU₀ : ∀ U : (Opens X₀)ᵒᵖ, U₀ ⟶ U) (ρ : ℂ →+* R₀.obj.obj U₀) (M : SheafOfModules R₀)
    (z : ℂ) (U : (Opens X₀)ᵒᵖ) (m : M.val.obj U) :
    ((scalarSheafEndomorphism X₀ R₀ U₀ iU₀ ρ M z).hom.app U).hom m =
      ((R₀.obj.map (iU₀ U)).hom (ρ z)) • m := by
  rfl

end HodgeAtoms
