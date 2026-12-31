module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.class_on_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.base_chart
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the entire source of a Cartesian chart detects equality and carries
a class represented by an ideal section to the ordinary conormal class. -/
theorem exists_conormalChartEvaluation {P Z : StackInGroupoids.{u}} {j : StackInGroupoids.Hom P Z}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z} (hj : Stack.IsClosedImmersion j)
    (c : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ))
    (hc : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap] :
    ∃ R : (dmConormalModule j hZ hP).val.obj (op c.source.object) → Γ(c.schemeMap.conormal.obj, ⊤),
      Function.Injective R ∧ (∀ x y, R (x + y) = R x + R y) ∧
      (∀ (a : Γ(c.source.U, ⊤)) x, R (dmChartFunction c.source a • x) = a • R x) ∧
      ∀ (σ : Γ(c.schemeMap.ker.sheaf, ⊤))
        (w : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op c.source.object)),
        dmConormalKernelInclusion j hZ hP c.source.object w =
          dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP c.square)
            (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) →
        R (dmConormalClass j hZ hP c.source.object w) =
          Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
            (c.schemeMap.pullbackSections c.schemeMap.ker.sheaf ⊤ σ) := by
  obtain ⟨e, he, -⟩ := existsUnique_isDmConormalChartComparison hj c hc
  let T : c.site := openChartObj c.source.object.V c.source.U c.source.chart ⊤
  let v := sliceChartArrow hP c.source.object T.object
  let M := dmConormalModule j hZ hP
  let φ := fun z => e.hom.val.app (op T) (M.val.map v.op z)
  let L := (dmChartMap c T).pullbackSections c.schemeMap.conormal.obj ⊤
  have bij : Function.Bijective L := by
    have hf : dmChartMap c T = (⊤ : c.source.U.Opens).ι :=
      schemeChartToBase_openChartObj c.source.object.V c.source.U c.source.chart ⊤
    dsimp only [L]
    rw [hf]
    have h := Scheme.Modules.bijective_pullbackSectionsLE_ι c.schemeMap.conormal.obj ⊤ ⊤ rfl
    exact ⟨fun x y heq => h.injective (by rw [Scheme.Hom.pullbackSectionsLE_top,
      Scheme.Hom.pullbackSectionsLE_top]; exact heq), fun z => by
      obtain ⟨x, hx⟩ := h.surjective z
      rw [Scheme.Hom.pullbackSectionsLE_top] at hx
      exact ⟨x, hx⟩⟩
  choose R hR using fun x => bij.surjective (φ x).down
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have hv : IsIso v := by
      refine @etaleSiteHom_isIso_of_underlying_isIso _ _ _ _ v ?_
      change IsIso (AlgSpace.ofScheme.map (⊤ : c.source.U.Opens).ι ≫ c.source.chart.inv)
      have : IsIso (⊤ : c.source.U.Opens).ι :=
        ⟨⟨c.source.U.topIso.inv, Scheme.ι_toIso_inv _, Scheme.toIso_inv_ι _⟩⟩
      infer_instance
    have hφ : φ x = φ y := ULift.ext ((hR x).symm.trans ((congrArg L h).trans (hR y)))
    have h₁ := congrArg (fun t => e.inv.val.app (op T) t) hφ
    have hi : ∀ z, e.inv.val.app (op T) (φ z) = M.val.map v.op z := fun z =>
      congrArg (fun k => k.val.app (op T) (M.val.map v.op z)) e.hom_inv_id
    have h₂ : M.val.map v.op x = M.val.map v.op y := by
      exact (hi x).symm.trans (h₁.trans (hi y))
    exact (ConcreteCategory.bijective_of_isIso (M.val.presheaf.map v.op)).injective h₂
  · intro x y
    apply bij.injective
    rw [map_add, hR, hR, hR]
    dsimp only [φ]
    rw [map_add, map_add]
    rfl
  · intro a x
    apply bij.injective
    rw [L.map_smulₛₗ, hR, hR]
    let W : SchemeChartEtaleObjectData P.toSchPseudofunctor := ⟨c.inStack T, T.U, T.chart⟩
    let b := (dmChartMap c T).appTop a
    let r := globalFunctionsMap T.chart.hom.hom ((representedGlobalSectionsEvaluation T.U).symm b)
    have hr : representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom r) = b := by
      dsimp only [r]
      rw [globalFunctionsMap_comp_apply, show T.chart.inv.hom ≫ T.chart.hom.hom = 𝟙 _ from
        congrArg (fun φ => φ.hom) T.chart.inv_hom_id, globalFunctionsMap_id_apply,
        RingEquiv.apply_symm_apply]
    have hy : M.val.map v.op (dmChartFunction c.source a • x) =
        (show (relativeChartRestriction c.source.object |>.obj M).val.obj (op T) from
          r • (show (relativeChartRestriction c.source.object |>.obj M).val.obj (op T) from
            M.val.map v.op x)) := by
      refine (M.val.map_smul v.op _ x).trans ?_
      refine Eq.trans ?_ (relativeChartRestriction_smul c.source.object M T r (M.val.map v.op x)).symm
      have hmap := dmChartFunction_map (Z := P) (W := c.source) (W' := W) v a
      erw [dmEtaleChartMap_sliceChartArrow hP c.source T, dmChartFunction_def W] at hmap
      exact congrArg (fun t => t • M.val.map v.op x) hmap
    dsimp only [φ]
    rw [hy, map_smul]
    have hs := etaleModuleRealization_smul_down c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap) T r (φ x)
    rw [hr] at hs
    exact hs
  · intro σ w hw
    apply bij.injective
    rw [hR]
    exact congrArg ULift.down (he.app_dmConormalClass c T σ w hw)

end HodgeAtoms
