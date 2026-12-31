module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import SymplecticGeometry.Geometry.Manifold.DeRham.SmoothFamily.GoodCover

@[expose] public section

open AlgebraicTopology CategoryTheory TauCeti
open scoped ContDiff Manifold

local notation "C₀" => ModuleCat.of ℂ ℂ

/-- The complex de Rham comparison on a compact complex manifold is bijective in every
degree. A closed form is exact if and only if all its smooth complex periods vanish,
and every singular cohomology class is represented by a closed form. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective"]
theorem HodgeAtoms.integrationComparison_bijective
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] :
    let C := (smoothSingularSubcomplex 𝓘(ℝ, E) Y : SSet).chainComplex C₀
    (∀ k, Function.Bijective (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k)) ∧
    (∀ k (φ : complexClosedForms 𝓘(ℝ, E) Y k),
      (∀ z : C.cycles k, (integrationCochain (R := ℂ) φ.val.val).hom (C.iCycles k z) = 0) ↔
        φ.val ∈ complexExactForms 𝓘(ℝ, E) Y k) ∧
    (∀ k, Function.Surjective ((HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k).comp
      (complexDeRhamCohomology.mk 𝓘(ℝ, E) k))) := by
  intro C
  let I := 𝓘(ℝ, E)
  let X := TopCat.of Y
  have bijective := HodgeAtoms.integrationComparison_bijective_degrees (E := E) Y
  refine ⟨bijective, ?_, fun k ↦
    (bijective k).surjective.comp (complexDeRhamCohomology.mk_surjective I k)⟩
  intro k φ
  constructor
  · intro h
    apply (complexDeRhamCohomology.mk_eq_zero_iff I k φ).mp
    let G := HodgeAtoms.complexDeRhamComparison I Y k
    apply (bijective k).injective
    change G (complexDeRhamCohomology.mk I k φ) = G 0
    rw [map_zero]
    let _ : Injective C₀ := Module.injective_object_of_injective_module ℂ ℂ
      (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
    let κ := X.singularKroneckerEquiv (R := C₀) (M := C₀) ℂ k
    apply κ.injective
    rw [map_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := (smoothSingularHomologyIso I Y C₀ k).toLinearEquiv.surjective v
    obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective k w
    change (κ (G (complexDeRhamCohomology.mk I k φ))).hom
      ((smoothSingularHomologyIso I Y C₀ k).hom (C.homologyπ k z)) = 0
    rw [show κ (G (complexDeRhamCohomology.mk I k φ)) =
      X.singularKronecker (R := C₀) (M := C₀) ℂ k (G (complexDeRhamCohomology.mk I k φ))
      from X.singularKroneckerEquiv_apply (R := C₀) (M := C₀) ℂ k _]
    rw [HodgeAtoms.complexDeRhamComparison_period I Y k φ z]
    exact h z
  · intro h z
    cases k with
    | zero =>
      rw [complexExactForms_zero, Submodule.mem_bot] at h
      rw [h]
      simp
    | succ n =>
      rw [complexExactForms_succ, LinearMap.mem_range] at h
      obtain ⟨ψ, hψ⟩ := h
      have hDerivative := congrArg Subtype.val hψ
      rw [complexMextDerivₗ_apply, mextDerivₗ_apply] at hDerivative
      rw [← hDerivative]
      exact integrationCochain_mextDeriv_apply_eq_zero (R := ℂ)
        (ψ.isSmoothForm.of_le (by simp)) (C.iCycles_d_apply (n + 1) n z)
