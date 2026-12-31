module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso.exterior_chart_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso.exterior_basis_section

public section

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- On a chart open, φ carries the exterior-power basis of coordinate wedges onto the chart
frame of holomorphic p-forms. -/
@[blueprint "holomorphicDeterminantWedgeChartTriangle"]
theorem holomorphicDeterminantWedgeChartTriangle
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (W : Opens Y) (hW : (W : Set Y) ⊆ c.source)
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
      S V α) :
    holomorphicExteriorChartBasisMap n p Y c hc W hW ≫ φ.over W =
      (SheafOfModules.freeHomEquiv ((holomorphicFormSheaf n p Y).over W)).symm
        (fun I => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n p Y) W).symm
          ((chartFrame n p Y c hc W hW).choose I)) := by
  classical
  -- The coordinate 1-forms `dz_i` on `W` and their increasing family `dz_{j_k}` along `J`.
  let α1 : Fin n → (holomorphicFormSheaf n 1 Y).val.obj (op W) :=
    fun i => (chartFrame n 1 Y c hc W hW).choose ((Set.powersetCard.ofSingleton : Fin n ≃ Set.powersetCard (Fin n) 1) i)
  apply (SheafOfModules.freeHomEquiv _).injective
  funext J
  rw [Equiv.apply_symm_apply]
  apply (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n p Y) W).injective
  rw [Equiv.apply_symm_apply]
  let αJ : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op W) :=
    fun k => α1 ((J : Finset (Fin n)).orderEmbOfFin (Set.powersetCard.card_eq J) k)
  -- The basis section indexed by `J`, read over `W`, is the sheafified wedge of `αJ`.
  have hbasis :
      (SheafOfModules.overSectionsEquiv
        ((SheafOfModules.exteriorPower (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y) p).obj
          (holomorphicFormSheaf n 1 Y)) W)
        (SheafOfModules.freeHomEquiv _ (holomorphicExteriorChartBasisMap n p Y c hc W hW) J) =
      (SheafOfModules.exteriorPowerIso p (holomorphicFormSheaf n 1 Y)).inv.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower
              (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj) p).obj
                (holomorphicFormSheaf n 1 Y).val)).app (op W)
                  (ModuleCat.exteriorPower.mk
                    (M := PresheafOfModulesOfCommRing.obj
                      (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj)
                      (holomorphicFormSheaf n 1 Y).val (op W)) αJ)) := by
    let σ := holomorphicOneFormChartGen n Y c hc W hW
    have : IsIso σ.π := holomorphicOneFormChartReindexIso n Y c hc W hW
    have : Finite σ.I := (inferInstance : Finite (Fin n))
    let : LinearOrder σ.I := (inferInstance : LinearOrder (Fin n))
    have key := generatingSectionsExteriorPowerSection σ p J
    have hs : ∀ i, (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n 1 Y) W) (σ.s i) = α1 i :=
      fun i => Equiv.apply_symm_apply _ _
    simp only [hs] at key
    have h2 : (σ.exteriorPower p).s (cast (σ.exteriorPower_I p).symm J) =
        (SheafOfModules.GeneratingSections.equivOfIso
          ((SheafOfModules.overExteriorPowerIso p (holomorphicFormSheaf n 1 Y) W ≪≫
            (SheafOfModules.exteriorPower ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).over W) p).mapIso
              (asIso σ.π).symm ≪≫
              SheafOfModules.exteriorPowerFreeIso σ.I p).symm)
          (SheafOfModules.free.generatingSections _)).s J := by
      congr 1
      · exact SheafOfModules.GeneratingSections.exteriorPower_def σ p
      · exact (cast_heq_iff_heq _ _ _).mpr (by rfl)
    have hLHS : (σ.exteriorPower p).s (cast (σ.exteriorPower_I p).symm J) =
        SheafOfModules.sectionsMap (holomorphicExteriorChartBasisMap n p Y c hc W hW)
          (SheafOfModules.freeSection J) := h2.trans (by rfl)
    rw [hLHS] at key
    exact (congrArg _ (SheafOfModules.freeHomEquiv_apply _ _)).trans key
  have hcomp :
      (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n p Y) W)
        (SheafOfModules.freeHomEquiv _ (holomorphicExteriorChartBasisMap n p Y c hc W hW ≫ φ.over W) J) =
      φ.val.app (op W)
        ((SheafOfModules.overSectionsEquiv
          ((SheafOfModules.exteriorPower (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y) p).obj
            (holomorphicFormSheaf n 1 Y)) W)
          (SheafOfModules.freeHomEquiv _ (holomorphicExteriorChartBasisMap n p Y c hc W hW) J)) := by
    rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.overSectionsEquiv_apply,
      SheafOfModules.overSectionsEquiv_apply]
    exact PresheafOfModules.pushforward_map_app_apply _ φ.val _ _
  rw [hcomp, hbasis, hφ]
  -- Both sides have the determinant values `det (dz_{j_k} (v_l))`.
  apply holomorphicFormValueInjective n p Y W
  funext y
  ext v
  rw [hS]
  have hp := (chartFrame n p Y c hc W hW).choose_spec.1 J y v
  have h1 : ∀ (i : Fin n) (w : Fin n → ℂ),
      holomorphicFormValue n 1 Y W (α1 i) y (fun _ => w) =
        (show Fin n → ℂ from mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c y.val w) i := by
    intro i w
    have h := (chartFrame n 1 Y c hc W hW).choose_spec.1 ((Set.powersetCard.ofSingleton : Fin n ≃ Set.powersetCard (Fin n) 1) i) y (fun _ => w)
    refine h.trans ?_
    rw [Matrix.det_unique]
    simp [Set.powersetCard.ofSingleton]
  have hp' : holomorphicFormValue n p Y W ((chartFrame n p Y c hc W hW).choose J) y v =
      Matrix.det (Matrix.of fun k l : Fin p =>
        (show Fin n → ℂ from mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c y.val (v l))
          ((J : Finset (Fin n)).orderEmbOfFin (Set.powersetCard.card_eq J) k)) := hp
  rw [hp']
  congr 1
  ext k l
  exact h1 _ (v l)

end HodgeAtoms
