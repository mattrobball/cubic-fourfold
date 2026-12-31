module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_test_section

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

theorem conormal_local_pair_transition {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c' c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    [AlgebraicGeometry.IsClosedImmersion c'.schemeMap]
    [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
    (e' : (relativeChartRestriction c'.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c'.source.object.V c'.source.U c'.source.chart.hom
        c'.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c'.schemeMap))
    (he' : IsDmConormalChartComparison c' e')
    (e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap))
    (he : IsDmConormalChartComparison c e)
    (g_et : c'.source.object ⟶ c.source.object)
    (r_et : c'.target.object ⟶ c.target.object)
    (hsq : ((sectionPairFunctor i hX hF).map r_et).hom.app (op c'.source.object) c'.square =
      ((sectionPairFunctor i hX hF).obj c.target.object).obj.map g_et.op c.square)
    (sq : IsPullback c'.schemeMap
      (dmEtaleChartMap (W := c.source) (W' := c'.source) g_et)
      (dmEtaleChartMap (W := c.target) (W' := c'.target) r_et)
      c.schemeMap)
    [Flat (dmEtaleChartMap (W := c.target) (W' := c'.target) r_et)]

    (T₀ : c'.site)
    (z : (dmConormalModule i hX hF).val.obj (op (c'.inStack T₀)))
    (n : Γ((Scheme.Modules.pullback (dmChartMap c' T₀)).obj c'.schemeMap.conormal.obj, ⊤))
    (hn : IsDmConormalLocalPair c' T₀ z n) :
    let Tc := etaleChartPush c'.source c.source g_et T₀
    let θ₀ := etaleChartPushIso c'.source c.source g_et T₀
    let gBase := dmEtaleChartMap (W := c.source) (W' := c'.source) g_et
    let q₀' := dmChartMap c' T₀
    let q₀ := dmChartMap c Tc
    let hq₀ : q₀' ≫ gBase = q₀ := (schemeChartToBase_etaleChartPush c'.source c.source g_et T₀).symm
    (e'.hom.val.app (op T₀) z).down =
      ((Scheme.Modules.pullback q₀').map (Stack.conormalCartesianMap sq)).app ⊤
        (((Scheme.Modules.pullbackComp q₀' gBase).inv.app c.schemeMap.conormal.obj).app ⊤
          (((Scheme.Modules.pullbackCongr hq₀.symm).hom.app c.schemeMap.conormal.obj).app ⊤
            (e.hom.val.app (op Tc) ((dmConormalModule i hX hF).val.map θ₀.inv.op z)).down)) := by
    intro Tc θ₀ gBase q₀' q₀ hq₀
    obtain ⟨W, π', a', s', x', ha', hx', hcl, -⟩ :=
      (isDmConormalLocalPair_iff c' T₀ z n).mp hn
    have w' := dmChartPairMap_comp_eq c' T₀ W π' a' ha'
    let rBase := dmEtaleChartMap (W := c.target) (W' := c'.target) r_et
    let π : W.object ⟶ c.target.object := π' ≫ r_et
    let a_c : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack Tc)) :=
      ((sectionPairFunctor i hX hF).obj W.object).obj.map θ₀.inv.op a'
    have ha_c : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack Tc)) a_c =
        dmChartRestrictedSquare c Tc := by
      rw [dmChartRestrictedSquare_def]
      have hnat1 : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack Tc)) a_c =
          ((sectionPairFunctor i hX hF).obj c.target.object).obj.map θ₀.inv.op
            (((sectionPairFunctor i hX hF).map π).hom.app (op (c'.inStack T₀)) a') :=
        (NatTrans.naturality_apply ((sectionPairFunctor i hX hF).map π).hom θ₀.inv.op a')
      refine hnat1.trans ?_
      have hcomp_sp : ((sectionPairFunctor i hX hF).map π).hom.app (op (c'.inStack T₀)) a' =
          ((sectionPairFunctor i hX hF).map r_et).hom.app (op (c'.inStack T₀))
            (((sectionPairFunctor i hX hF).map π').hom.app (op (c'.inStack T₀)) a') := by
        dsimp only [π]
        rw [CategoryTheory.Functor.map_comp]
        rfl
      rw [hcomp_sp, ha', dmChartRestrictedSquare_def]
      have hnat2 := NatTrans.naturality_apply
        ((sectionPairFunctor i hX hF).map r_et).hom
        (sliceChartArrow hF c'.source.object T₀.object).op c'.square
      erw [hnat2, hsq]
      have hcomp_map : ((sectionPairFunctor i hX hF).obj c.target.object).obj.map θ₀.inv.op
          (((sectionPairFunctor i hX hF).obj c.target.object).obj.map
            (sliceChartArrow hF c'.source.object T₀.object).op
            (((sectionPairFunctor i hX hF).obj c.target.object).obj.map g_et.op c.square)) =
          ((sectionPairFunctor i hX hF).obj c.target.object).obj.map
            (θ₀.inv ≫ sliceChartArrow hF c'.source.object T₀.object ≫ g_et).op c.square := by
        simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
        rfl
      rw [hcomp_map]
      have htr : θ₀.inv ≫ sliceChartArrow hF c'.source.object T₀.object ≫ g_et =
          sliceChartArrow hF c.source.object Tc.object := by
        rw [← etaleChartPushIso_comp_sliceChartArrow hF c'.source c.source g_et T₀,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [htr]
      rfl
    have hpair_eq : dmChartPairMap c Tc W a_c = dmChartPairMap c' T₀ W a' := by
      rw [dmChartPairMap_def, dmChartPairMap_def]
      have hres := relativeChartMap_restrict i hF hX
        (V := ⟨c'.inStack T₀, T₀.U, T₀.chart⟩) (V' := ⟨c.inStack Tc, Tc.U, Tc.chart⟩)
        θ₀.inv W a'
      refine hres.trans ?_
      have hθid : dmEtaleChartMap (Z := F)
          (W := ⟨c'.inStack T₀, T₀.U, T₀.chart⟩) (W' := ⟨c.inStack Tc, Tc.U, Tc.chart⟩) θ₀.inv =
          𝟙 T₀.U := by
        rw [dmEtaleChartMap_def]
        apply AlgSpace.ofScheme.map_injective
        rw [AlgSpace.ofScheme.map_preimage, CategoryTheory.Functor.map_id]
        change T₀.chart.inv ≫ θ₀.inv.φ ≫ T₀.chart.hom = 𝟙 _
        rw [etaleChartPushIso_inv_φ, Category.id_comp, Iso.inv_hom_id]
      rw [hθid, Category.id_comp]
    let t' := dmChartPairMap c' T₀ W a'
    let t_c := dmChartPairMap c Tc W a_c
    let p' := dmEtaleChartMap (W := c'.target) (W' := W) π'
    let p := dmEtaleChartMap (W := c.target) (W' := W) π
    have hp : p = p' ≫ rBase := dmEtaleChartMap_comp π' r_et

    have w_c : t_c ≫ p = q₀ ≫ c.schemeMap := dmChartPairMap_comp_eq c Tc W π a_c ha_c
    have w_c' : t' ≫ p = q₀ ≫ c.schemeMap := by exact (congrArg (fun t => t ≫ p) hpair_eq.symm).trans w_c
    obtain ⟨s, hb_eq, htest⟩ := conormal_test_section_flat sq t' p' p hp q₀' q₀ hq₀ w' w_c' s'
    let x_c : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack Tc)) :=
      (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map θ₀.inv.op x'
    have hx_c : dmConormalKernelInclusion i hX hF _ x_c =
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a_c)
          (dmChartFunction W (((Scheme.Modules.pullback p).map c.schemeMap.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso p).hom).app ⊤ s)) := by
      unfold x_c
      rw [dmConormalKernelInclusion_restrict, hx', hb_eq]
      have hpb := dmConormalPulledBackFunction_chart_restrict (i := i) (hX := hX) (hF := hF)
        (W := W) (W' := W) (𝟙 W.object) θ₀.inv a' a_c (by simp [a_c])
        (((Scheme.Modules.pullback p').map c'.schemeMap.ker.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso p').hom).app ⊤ s')
      have hid_map : dmEtaleChartMap (W := W) (W' := W) (𝟙 W.object) = 𝟙 W.U := by
        rw [dmEtaleChartMap_def]
        apply AlgSpace.ofScheme.map_injective
        rw [AlgSpace.ofScheme.map_preimage, CategoryTheory.Functor.map_id]
        change W.chart.inv ≫ 𝟙 W.object.V ≫ W.chart.hom = 𝟙 _
        rw [Category.id_comp, Iso.inv_hom_id]
      rw [hid_map] at hpb
      refine hpb.trans ?_
      congr 1
    have he_c := (isDmConormalChartComparison_iff c e).mp he Tc W π a_c ha_c w_c s x_c hx_c
    have hcls : (dmConormalModule i hX hF).val.map θ₀.inv.op (dmConormalClass i hX hF _ x') =
        dmConormalClass i hX hF _ x_c := dmConormalClass_restrict hF hX i θ₀.inv x'

    have he_new := (isDmConormalChartComparison_iff c' e').mp he' T₀ W π' a' ha' w' s' x' hx'
    rw [← hcl, he_new, hcls, he_c, schemeModulePullbackSquare_def, schemeModulePullbackSquare_def]
    have htc_eq : ∀ (t₁ t₂ : T₀.U ⟶ W.U) (ht : t₁ = t₂)
        (w₁ : t₁ ≫ p = q₀ ≫ c.schemeMap) (w₂ : t₂ ≫ p = q₀ ≫ c.schemeMap),
        ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨w₁⟩).hom.app c.schemeMap.ker.sheaf).app ⊤
          (t₁.pullbackSections _ ⊤ s) =
        ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨w₂⟩).hom.app c.schemeMap.ker.sheaf).app ⊤
          (t₂.pullbackSections _ ⊤ s) := by
      rintro t₁ _ rfl _ _; rfl
    erw [htc_eq t_c t' hpair_eq w_c w_c']
    exact htest.symm

end HodgeAtoms.Stack
