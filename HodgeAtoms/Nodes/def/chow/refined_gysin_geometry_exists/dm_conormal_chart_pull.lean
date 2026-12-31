module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_local_pair_transition
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_comparison_restrict
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_local_ext

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

theorem isDmConormalChartComparison_pull {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (hi : Stack.IsClosedImmersion i)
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
    (T' : c'.site)
    (y : (dmConormalModule i hX hF).val.obj (op (c.inStack (etaleChartPush c'.source c.source g_et T')))) :
    let T_c := etaleChartPush c'.source c.source g_et T'
    let θ := etaleChartPushIso c'.source c.source g_et T'
    let gBase := dmEtaleChartMap (W := c.source) (W' := c'.source) g_et
    let q' := dmChartMap c' T'
    let q := dmChartMap c T_c
    let hq : q' ≫ gBase = q := (schemeChartToBase_etaleChartPush c'.source c.source g_et T').symm
    (e'.hom.val.app (op T') ((dmConormalModule i hX hF).val.map θ.hom.op y)).down =
      ((Scheme.Modules.pullback q').map (Stack.conormalCartesianMap sq)).app ⊤
        (((Scheme.Modules.pullbackComp q' gBase).inv.app c.schemeMap.conormal.obj).app ⊤
          (((Scheme.Modules.pullbackCongr hq.symm).hom.app c.schemeMap.conormal.obj).app ⊤
            (e.hom.val.app (op T_c) y).down)) := by
  intro T_c θ gBase q' q hq

  let M := (relativeChartRestriction c'.source.object).obj (dmConormalModule i hX hF)
  let N := etaleModuleRealization c'.source.object.V c'.source.U c'.source.chart.hom
    c'.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c'.schemeMap)
  let P : ∀ T : c'.site, M.val.obj (op T) → N.val.obj (op T) := fun T z =>
    let S := etaleChartPush c'.source c.source g_et T
    let φ := etaleChartPushIso c'.source c.source g_et T
    let h := schemeChartToBase_etaleChartPush c'.source c.source g_et T
    ULift.up (((Scheme.Modules.pullback (dmChartMap c' T)).map (conormalCartesianMap sq)).app ⊤
      (((Scheme.Modules.pullbackComp (dmChartMap c' T) gBase).inv.app c.schemeMap.conormal.obj).app ⊤
        (((Scheme.Modules.pullbackCongr h).hom.app c.schemeMap.conormal.obj).app ⊤
          (e.hom.val.app (op S) ((dmConormalModule i hX hF).val.map φ.inv.op z)).down)))
  have res : ∀ {T₁ T₂ : c'.site} (f : T₁ ⟶ T₂) (z : M.val.obj (op T₂)),
      N.val.map f.op (P T₂ z) = P T₁ (M.val.map f.op z) := by
    exact fun f z => conormalComparison_restrict c' c e g_et r_et sq f z
  have ext := conormalComparison_ext_local hi c' e' P res (by
    intro T z n hn
    apply ULift.ext
    exact conormal_local_pair_transition c' c e' he' e he g_et r_et hsq sq T z n hn)
  refine (congrArg ULift.down (ext T' ((dmConormalModule i hX hF).val.map θ.hom.op y))).trans ?_
  have hid : (dmConormalModule i hX hF).val.map θ.inv.op
      ((dmConormalModule i hX hF).val.map θ.hom.op y) = y := by
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id]
    exact ConcreteCategory.congr_hom ((dmConormalModule i hX hF).val.map_id _) y
  dsimp only [P]
  rw [hid]

end HodgeAtoms.Stack
