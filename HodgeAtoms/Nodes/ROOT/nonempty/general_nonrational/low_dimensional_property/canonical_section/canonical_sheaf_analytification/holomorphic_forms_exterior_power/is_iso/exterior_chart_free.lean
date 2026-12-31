module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso.chart_free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame_public.chartFrame
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over

@[expose] public section

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- Reindexing the chart frame of holomorphic 1-forms along singletons gives an isomorphism from
the free sheaf on `{1, ..., n}`. -/
@[blueprint "holomorphicOneFormChartReindexIso"]
theorem holomorphicOneFormChartReindexIso
    (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (W : Opens Y) (hW : (W : Set Y) ⊆ c.source) :
    IsIso ((SheafOfModules.freeHomEquiv ((holomorphicFormSheaf n 1 Y).over W)).symm
      (fun i : Fin n => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n 1 Y) W).symm
        ((chartFrame n 1 Y c hc W hW).choose ((Set.powersetCard.ofSingleton : Fin n ≃ Set.powersetCard (Fin n) 1) i)))) := by
  let M := (holomorphicFormSheaf n 1 Y).over W
  let s : Set.powersetCard (Fin n) 1 → M.sections :=
    fun I => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n 1 Y) W).symm
      ((chartFrame n 1 Y c hc W hW).choose I)
  have hcard : IsIso (M.freeHomEquiv.symm s) := holomorphicFormChartFree n 1 Y c hc W hW
  let e := (Set.powersetCard.ofSingleton : Fin n ≃ Set.powersetCard (Fin n) 1)
  let Rng := (TauCeti.SheafOfModules.ringCatSheaf
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).over W
  have hmap (f : Fin n → Set.powersetCard (Fin n) 1) :
      SheafOfModules.freeMap (R := Rng) f =
        (SheafOfModules.freeHomEquiv
            (SheafOfModules.free (R := Rng) (Set.powersetCard (Fin n) 1))).symm
          (fun i => SheafOfModules.freeSection (R := Rng) (f i)) := by
    apply (SheafOfModules.freeHomEquiv
      (SheafOfModules.free (R := Rng) (Set.powersetCard (Fin n) 1))).injective
    rw [SheafOfModules.freeHomEquiv_freeMap]
    exact ((SheafOfModules.freeHomEquiv
      (SheafOfModules.free (R := Rng) (Set.powersetCard (Fin n) 1))).apply_symm_apply
        (fun i => SheafOfModules.freeSection (R := Rng) (f i))).symm
  have hfree : IsIso (SheafOfModules.freeMap (R := Rng) (e : Fin n → _)) := by
    rw [hmap]
    refine ⟨?_⟩
    refine ⟨(SheafOfModules.freeHomEquiv _).symm
        (fun i => SheafOfModules.freeSection (R := Rng) (e.symm i)), ?_, ?_⟩
    · apply (SheafOfModules.freeHomEquiv (SheafOfModules.free (R := Rng) (Fin n))).injective
      ext i
      simp [SheafOfModules.freeHomEquiv_comp_apply,
        SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, Equiv.symm_apply_apply]
    · apply (SheafOfModules.freeHomEquiv
        (SheafOfModules.free (R := Rng) (Set.powersetCard (Fin n) 1))).injective
      ext i
      simp [SheafOfModules.freeHomEquiv_comp_apply,
        SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, Equiv.apply_symm_apply]
  have heq :
      SheafOfModules.freeMap (R := Rng) (e : Fin n → _) ≫ M.freeHomEquiv.symm s =
        M.freeHomEquiv.symm (fun i => s (e i)) := by
    rw [hmap]
    simpa [SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection] using
      (SheafOfModules.freeHomEquiv_symm_comp
        (fun i => SheafOfModules.freeSection (R := Rng) (e i)) (M.freeHomEquiv.symm s))
  rw [← heq]
  infer_instance

/-- Generating sections of holomorphic 1-forms over a chart open, indexed by coordinate
differentials `dz_i`. -/
@[blueprint "holomorphicOneFormChartGen"]
noncomputable def holomorphicOneFormChartGen
    (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (W : Opens Y) (hW : (W : Set Y) ⊆ c.source) :
    ((holomorphicFormSheaf n 1 Y).over W).GeneratingSections where
  I := Fin n
  s i := (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n 1 Y) W).symm
    ((chartFrame n 1 Y c hc W hW).choose ((Set.powersetCard.ofSingleton : Fin n ≃ Set.powersetCard (Fin n) 1) i))
  epi := by
    have : IsIso (((holomorphicFormSheaf n 1 Y).over W).freeHomEquiv.symm
        (fun i : Fin n => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n 1 Y) W).symm
          ((chartFrame n 1 Y c hc W hW).choose ((Set.powersetCard.ofSingleton : Fin n ≃ Set.powersetCard (Fin n) 1) i)))) :=
      holomorphicOneFormChartReindexIso n Y c hc W hW
    infer_instance

/-- The free basis of wedges of the coordinate 1-forms, packaged with the proof that it is an
isomorphism onto the sheafified exterior power over the chart open. -/
@[blueprint "holomorphicExteriorChartBasisPack"]
noncomputable def holomorphicExteriorChartBasisPack
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (W : Opens Y) (hW : (W : Set Y) ⊆ c.source) :
    {f : SheafOfModules.free
        (R := (TauCeti.SheafOfModules.ringCatSheaf
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).over W)
        (Set.powersetCard (Fin n) p) ⟶
      (((SheafOfModules.exteriorPower
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y) p).obj
          (holomorphicFormSheaf n 1 Y)).over W) // IsIso f} :=
  let σ := holomorphicOneFormChartGen n Y c hc W hW
  have : IsIso σ.π := holomorphicOneFormChartReindexIso n Y c hc W hW
  let e := SheafOfModules.overExteriorPowerIso p (holomorphicFormSheaf n 1 Y) W ≪≫
    (SheafOfModules.exteriorPower
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).over W) p).mapIso
        (asIso σ.π).symm ≪≫
    SheafOfModules.exteriorPowerFreeIso (Fin n) p
  ⟨e.inv, Iso.isIso_inv e⟩

/-- The free basis of wedges of the coordinate 1-forms, as a map into the sheafified exterior
power over the chart open. -/
@[blueprint "holomorphicExteriorChartBasisMap"]
noncomputable abbrev holomorphicExteriorChartBasisMap
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (W : Opens Y) (hW : (W : Set Y) ⊆ c.source) :=
  (holomorphicExteriorChartBasisPack n p Y c hc W hW).1

end HodgeAtoms
