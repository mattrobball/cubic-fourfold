module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
public import HodgeAtoms.Nodes.«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle_public.normedAddCommGroup

@[expose] public section

open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle

namespace HodgeAtoms


/-- The sheaf of holomorphic sections of the existing holomorphic exterior-cotangent bundle,
with its module structure over the existing holomorphic-function sheaf. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf"]
noncomputable def holomorphicFormSheaf
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    SheafOfModules ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)) := by
  let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p
    (E := Fin n → ℂ) (by simp) Y
  let Z := B.1
  letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω :=
    ⟨B.2.1⟩
  exact HodgeAtoms.holomorphicSectionSheaf n Y _ _ Z

end HodgeAtoms
