module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

set_option backward.isDefEq.respectTransparency false in
/-- A global ideal section gives the same generator for the chart comparison and
the defining formula for the stack conormal differential. -/
theorem dmConormalChart_global_generator {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (p : StackInGroupoids.Hom X Y) (c : Chart) [IsClosedImmersion c.schemeMap]
    (e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap))
    (he : IsDmConormalChartComparison c e) (T : c.site) (s : Γ(c.schemeMap.ker.sheaf, ⊤)) :
    let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap
    ∃ y : (dmConormalModule i hX hF).val.obj (op (c.inStack T)),
      e.hom.val.app (op T) y = ULift.up ((dmChartMap c T).pullbackSections _ ⊤
        (Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
          (c.schemeMap.pullbackSections _ ⊤ s))) ∧
      (dmConormalDifferential hF hX hY i p).val.app (op (c.inStack T)) y =
        dmEvaluateDirectImage i hX hF _
          (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
          (((dmModulePullbackAdj i hX hF).unit.app Ω.1).val.app (op c.target.object)
            (Ω.2.d (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ s)))) := by
  let a := dmChartRestrictedSquare c T
  let π := 𝟙 c.target.object
  let ρ := dmEtaleChartMap (Z := X) (W := c.target) (W' := c.target) π
  have ha : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a = a := by
    rw [show π = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    rfl
  have w := dmChartPairMap_comp_eq c T c.target π a ha
  let t := ρ.pullbackSections c.schemeMap.ker.sheaf ⊤ s
  let b : Γ(c.target.U, ⊤) := ((Scheme.Modules.pullback ρ).map c.schemeMap.ker.sheafι ≫
    (Scheme.Modules.pullbackObjUnitIso ρ).hom).app ⊤ t
  have hb : (dmChartPairMap c T c.target a).appTop b = 0 := by
    refine appTop_eq_zero_of_mem_comap_ker c.schemeMap ρ
      (dmChartPairMap c T c.target a) (dmChartMap c T) w _ ?_
    have h := conormalFunction_eq_sheafι c.schemeMap ρ t
    exact Eq.mpr (congrArg (fun z : Γ(c.target.U, ⊤) =>
      z ∈ (c.schemeMap.ker.comap ρ).sections ⊤) h)
      ((c.schemeMap.ker.comap ρ).sheafι_app_mem ⊤ ((c.schemeMap.ker.pullbackSheafHom ρ).app ⊤ t))
  obtain ⟨j, hj, hk⟩ := dmConormalKernelInclusion_spec i hX hF
  have h0 : (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op (c.inStack T))
      (dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
        (dmChartFunction c.target b)) = 0 := by
    rw [dmConormalPulledBackFunction_def]
    refine (dmStructureMap_chartFunction i hX hF ⟨c.inStack T, T.U, T.chart⟩ c.target a b).trans ?_
    rw [← dmChartPairMap_def c T c.target a, hb]
    obtain ⟨r, hr⟩ := exists_dmChartFunction_equiv (Z := F) ⟨c.inStack T, T.U, T.chart⟩
    rw [hr, map_zero]
  obtain ⟨x, hx⟩ := (hk (op (c.inStack T))).2.2 _ h0
  have hx' := (hj _ x).symm.trans hx
  refine ⟨dmConormalClass i hX hF _ x, ?_, ?_⟩
  · refine ((isDmConormalChartComparison_iff c e).mp he T c.target π a ha w t x hx').trans ?_
    rw [schemeModulePullbackSquare_def]
    unfold t
    erw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections ⟨w⟩,
      Scheme.Hom.pullbackSections_naturality (dmChartMap c T) _ ⊤]
  · have hb' : b = ρ.appTop (c.schemeMap.ker.sheafι.app ⊤ s) := by
      unfold b t
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      erw [Scheme.Hom.pullbackSections_naturality ρ _ ⊤]
      erw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply ρ
        (Scheme.Modules.pullbackObjUnitIso ρ).hom ⊤,
        Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
      rfl
    have hf := dmChartFunction_map (Z := X) (W := c.target) (W' := c.target) π
      (c.schemeMap.ker.sheafι.app ⊤ s)
    have heq : dmChartFunction c.target b =
        dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ s) := by
      rw [hb']
      refine hf.symm.trans ?_
      rw [show π = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id]
      rfl
    refine ((dmConormalDifferential_spec hF hX hY i p).app_dmConormalClass
      c.target.object (c.inStack T) _ (dmChartFunction c.target b) x hx').trans ?_
    rw [heq]

end HodgeAtoms
