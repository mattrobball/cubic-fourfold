module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import Mathlib.CategoryTheory.Sites.Spaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso.chart_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso.chart_free
public import Mathlib.Algebra.Category.Grp.Adjunctions

@[expose] public section
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite Bundle
namespace HodgeAtoms
variable (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
/-- Held proof obligation: a morphism whose values on sheafified generators are
the pointwise determinant wedge is an isomorphism of holomorphic form sheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso"]
theorem holomorphicDeterminantWedgeIsIso
    (S : ∀ (V : Opens Y), (Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)) →
      (holomorphicFormSheaf n p Y).val.obj (op V))
    (hS :
      ∀ (V : Opens Y) (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V))
        (y : V) (v : Fin p → Fin n → ℂ),
      holomorphicFormValue n p Y V (S V α) y v =
        Matrix.det (Matrix.of fun k l : Fin p =>
          holomorphicFormValue n 1 Y V (α k) y (fun _ => v l)))
    (φ : (SheafOfModules.exteriorPower (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y) p).obj
      (holomorphicFormSheaf n 1 Y) ⟶ holomorphicFormSheaf n p Y)
    (hφ : ∀ (V : Opens Y)
    (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)),
    (φ).val.app (op V)
      ((SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).inv.val.app (op V)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower
              (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj
                (holomorphicFormSheaf n 1 Y).val)).app (op V)
                  (ModuleCat.exteriorPower.mk
                    (M := PresheafOfModulesOfCommRing.obj
                      (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj)
                      (holomorphicFormSheaf n 1 Y).val (op V)) α))) =
      S V α) : IsIso φ := by
  -- Chart sources of the maximal holomorphic atlas cover `Y`.
  let Chart := {c : OpenPartialHomeomorph Y (Fin n → ℂ) //
    c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y}
  let W : Chart → Opens Y := fun c ↦ ⟨c.1.source, c.1.open_source⟩
  have hcov : (Opens.grothendieckTopology Y).CoversTop W :=
    (Opens.coversTop_iff Y W).mpr <| by
      refine TopologicalSpace.IsOpenCover.mk ?_
      rw [eq_top_iff]
      intro y _
      exact Opens.mem_iSup.mpr
        ⟨⟨chartAt (Fin n → ℂ) y,
            IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) y⟩,
          mem_chart_source (Fin n → ℂ) y⟩
  -- On each chart the restricted morphism is an isomorphism, so the global morphism is one.
  refine SheafOfModules.isIso_of_coversTop hcov fun c ↦ ?_
  have hW : ((W c) : Set Y) ⊆ c.1.source := fun _ hx => hx
  have htri := holomorphicDeterminantWedgeChartTriangle n p Y c.1 c.2 (W c) hW S hS φ hφ
  have hext : IsIso (holomorphicExteriorChartBasisMap n p Y c.1 c.2 (W c) hW) :=
    (holomorphicExteriorChartBasisPack n p Y c.1 c.2 (W c) hW).2
  have hform : IsIso
      ((SheafOfModules.freeHomEquiv ((holomorphicFormSheaf n p Y).over (W c))).symm
        (fun I => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n p Y) (W c)).symm
          ((chartFrame n p Y c.1 c.2 (W c) hW).choose I))) :=
    holomorphicFormChartFree n p Y c.1 c.2 (W c) hW
  have hfac : φ.over (W c) =
      inv (holomorphicExteriorChartBasisMap n p Y c.1 c.2 (W c) hW) ≫
        (SheafOfModules.freeHomEquiv ((holomorphicFormSheaf n p Y).over (W c))).symm
          (fun I => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n p Y) (W c)).symm
            ((chartFrame n p Y c.1 c.2 (W c) hW).choose I)) := by
    rw [← htri, IsIso.inv_hom_id_assoc]
  rw [hfac]
  infer_instance
end HodgeAtoms
