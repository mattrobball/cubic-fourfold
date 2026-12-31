module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.section_smooth

@[expose] public section
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle
namespace HodgeAtoms
variable (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
/-- The pointwise determinant wedge of holomorphic one-form sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_section"]
noncomputable def holomorphicDeterminantWedgeSection (V : Opens Y)
    (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)) :
    (holomorphicFormSheaf n p Y).val.obj (op V) :=
  by
    let Z := (holomorphicExteriorCotangentBundle n p
      (E := Fin n → ℂ) (by simp) Y).1
    letI : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
      ⟨(holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y).2.1⟩
    let incl : ContMDiffMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) V Y ω :=
      ⟨Subtype.val, contMDiff_subtype_val⟩
    -- analyticity into the pullback to `V` gives analyticity into the total space of `Z`
    letI : ContMDiffVectorBundle ω (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) (⇑incl *ᵖ Z.Fiber)
        𝓘(ℂ, Fin n → ℂ) :=
      ContMDiffVectorBundle.pullback _ Z.Fiber _ incl
    have key (s : (x : V) → (⇑incl *ᵖ Z.Fiber) x) :
        ContMDiff 𝓘(ℂ, Fin n → ℂ)
          (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))) ω
          (fun x : V => TotalSpace.mk' (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))
            (E := ⇑incl *ᵖ Z.Fiber) x (s x)) ↔
        ContMDiff 𝓘(ℂ, Fin n → ℂ)
          (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))) ω
          (fun x : V => TotalSpace.mk' (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))
            (E := Z.Fiber) (x : Y) (s x)) := by
      refine forall_congr' fun x => ?_
      rw [contMDiffAt_section_iff, contMDiffAt_totalSpace_iff]
      exact (and_iff_right (contMDiff_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) x)).symm
    exact TauCeti.holomorphicSectionSheaf.ofContMDiff _
      ((key _).mp (holomorphicWedgeSectionSmooth n p Y V α))

end HodgeAtoms
