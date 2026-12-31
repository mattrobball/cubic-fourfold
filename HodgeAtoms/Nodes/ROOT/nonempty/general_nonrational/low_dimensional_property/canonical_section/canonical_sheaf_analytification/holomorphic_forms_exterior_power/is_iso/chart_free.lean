module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso.restrict_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame_public.chartFrame
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over

public section

open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle

namespace HodgeAtoms

/-- On an open inside a holomorphic chart, the chart-frame p-forms `dz_I` are a basis of every
smaller open, so the sheaf of holomorphic p-forms is free on that open. -/
@[blueprint "holomorphicFormChartFree"]
theorem holomorphicFormChartFree
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (W : Opens Y) (hW : (W : Set Y) ⊆ c.source) :
    IsIso ((SheafOfModules.freeHomEquiv ((holomorphicFormSheaf n p Y).over W)).symm
      (fun I => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n p Y) W).symm
        ((chartFrame n p Y c hc W hW).choose I))) := by
  classical
  let s : Set.powersetCard (Fin n) p → (holomorphicFormSheaf n p Y).val.obj (op W) :=
    (chartFrame n p Y c hc W hW).choose
  have hs := (chartFrame n p Y c hc W hW).choose_spec.1
  refine holomorphicFormRestrictBasisFree n p Y W s ?_
  intro V hVW
  have hV : (V : Set Y) ⊆ c.source := (SetLike.coe_subset_coe.mpr hVW).trans hW
  obtain ⟨B, hB, _⟩ := chartFrame n p Y c hc V hV
  refine ⟨B, fun I => ?_⟩
  let Z := (holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y).1
  have : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
    ⟨(holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y).2.1⟩
  apply TauCeti.holomorphicSectionSheaf.ext (I := 𝓘(ℂ, Fin n → ℂ))
    (F := ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) (V := Z.Fiber)
  intro y
  apply (exteriorCotangentToAlternating (E := Fin n → ℂ) p).injective
  rw [ContinuousAlternatingMap.ext_iff]
  intro v
  have hBy := hB I y v
  have hsy := hs I ⟨(y : Y), hVW y.property⟩ v
  rw [hBy]
  have hsame :
      ((holomorphicFormSheaf n p Y).val.map (homOfLE hVW).op (s I)) =
        (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
          (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber).obj.map (homOfLE hVW).op (s I) :=
    rfl
  rw [hsame]
  have hval :
      (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
          (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
          ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber).obj.map (homOfLE hVW).op (s I)) y) =
        (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
          (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber (s I) ⟨(y : Y), hVW y.property⟩) := by
    exact TauCeti.holomorphicSectionSheaf.map_apply (homOfLE hVW).op (s I) y
  rw [hval]
  exact hsy.symm

end HodgeAtoms
