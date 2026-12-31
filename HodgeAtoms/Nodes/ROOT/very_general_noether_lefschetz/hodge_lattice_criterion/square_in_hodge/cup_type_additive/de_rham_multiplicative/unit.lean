module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The constant 1-form in degree zero maps to the cup unit. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.unit"]
theorem deRhamUnit
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] :
    ∃ unitForm : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ 0,
      (∀ y : Y, (unitForm : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℂ) y =
        TauCeti.RoughForm.ofFunction 𝓘(ℝ, E) (fun _ : Y => (1 : ℂ)) y) ∧
      ∃ hunit : unitForm ∈ TauCeti.complexClosedForms (𝓘(ℝ, E)) Y 0,
        HodgeAtoms.deRhamClassMap (E := E) Y 0 ⟨unitForm, hunit⟩ =
          TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y) := by
  let u : C^∞⟮𝓘(ℝ, E), Y; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.const (1 : ℂ)
  let unitForm : TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ 0 := TauCeti.SmoothForm.ofFunction u
  have hunitForm_val : unitForm.val =
      TauCeti.RoughForm.ofFunction 𝓘(ℝ, E) (fun _ : Y => (1 : ℂ)) := by
    have hu : (u : Y → ℂ) = fun _ : Y => (1 : ℂ) := by funext y; rfl
    simp only [unitForm, TauCeti.SmoothForm.coe_ofFunction, hu]
  have hunit : unitForm ∈ TauCeti.complexClosedForms 𝓘(ℝ, E) Y 0 := by
    rw [TauCeti.mem_complexClosedForms]
    apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply, hunitForm_val]
    funext y
    have hev : (fun _ : Y => (1 : ℂ)) =ᶠ[nhds y] (fun _ : Y => (1 : ℂ)) :=
      Filter.EventuallyEq.refl _ _
    exact TauCeti.mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const hev
  have hunit_eq : HodgeAtoms.deRhamClassMap (E := E) Y 0 ⟨unitForm, hunit⟩ =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y) := by
    apply TauCeti.singularCohomologyZero_ext
    intro x
    rw [TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne]
    have hdecomp : HodgeAtoms.deRhamClassMap (E := E) Y 0 ⟨unitForm, hunit⟩ =
        HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y 0
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) 0 ⟨unitForm, hunit⟩) := by
      rw [HodgeAtoms.deRhamClassMap_eq]
      rfl
    rw [hdecomp, TauCeti.singularCohomologyZeroEval_apply]
    have hx := congrArg (fun m => ModuleCat.Hom.hom m (1 : ℂ))
      (TauCeti.ιHomology₀_smoothSingularHomologyIso_hom 𝓘(ℝ, E) Y (ModuleCat.of ℂ ℂ) x)
    simp only [SSet.ιHomology₀_def, ModuleCat.hom_comp, LinearMap.comp_apply] at hx
    replace hx : (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat ℂ))
        (X := TopCat.of Y) x).hom 1 = _ := hx.symm
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hx,
      HodgeAtoms.complexDeRhamComparison_period,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.liftCycles_i_assoc, ConcreteCategory.comp_apply,
      TauCeti.integrationCochain_ιChainComplex]
    rw [hunitForm_val, TauCeti.SmoothSimplex.integral_equiv₀_symm_ofFunction]
    simp
  exact ⟨unitForm, fun y => by rw [hunitForm_val], hunit, hunit_eq⟩

end HodgeAtoms
