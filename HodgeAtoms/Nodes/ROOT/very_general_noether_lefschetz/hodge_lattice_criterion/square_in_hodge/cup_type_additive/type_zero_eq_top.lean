module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

@[expose] public section

open scoped ContDiff Manifold

universe u v

@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.type_zero_eq_top"]
theorem typeZeroEqTop
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ⊤ Y] :
    (letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1;
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms 0 0).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y 0).toLinearMap) = ⊤ ∧
    ∃ one : (HodgeAtoms.smoothKForms (E := E) Y).1 0,
      one ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
        (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1;
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms 0 0).comap
          (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y 0).toLinearMap) ∧
      ∀ y : Y,
        (one : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℂ) y =
          ContinuousAlternatingMap.constOfIsEmpty ℝ
            (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (1 : ℂ) := by
  let : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  have htop :
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms 0 0).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y 0).toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro η
    rw [Submodule.mem_comap, TauCeti.SmoothAlmostComplexStructure.mem_typeForms]
    exact TauCeti.SmoothForm.isOfType_zero_zero _ _
  refine ⟨htop, ?_⟩
  obtain ⟨_, _, _, ⟨one, hone, _, _⟩, _⟩ := (HodgeAtoms.smoothKForms (E := E) Y).2.2.2.2.2
  refine ⟨one, ?_, hone⟩
  rw [htop]
  exact Submodule.mem_top

end
