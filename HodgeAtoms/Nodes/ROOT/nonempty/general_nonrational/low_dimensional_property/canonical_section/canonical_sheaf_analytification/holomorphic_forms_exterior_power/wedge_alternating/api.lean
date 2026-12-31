module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

/-- The value of a holomorphic exterior cotangent section, unfolded: it is the
exterior pairing applied to the underlying TauCeti section value. -/
theorem HodgeAtoms.holomorphicFormValue_apply
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (V : Opens Y) (s : (HodgeAtoms.holomorphicFormSheaf n p Y).val.obj (op V)) (y : V) :
    HodgeAtoms.holomorphicFormValue n p Y V s y =
      HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ) p
        (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
          (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))
          (HodgeAtoms.holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y).1.Fiber
            s y) := by
  rfl
