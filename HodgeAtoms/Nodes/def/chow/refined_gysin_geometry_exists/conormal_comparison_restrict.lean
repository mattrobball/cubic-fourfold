module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_restrict

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The transported conormal comparison respects restriction on the test site. -/
theorem conormalComparison_restrict {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (c' c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    [AlgebraicGeometry.IsClosedImmersion c'.schemeMap]
    [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
    (e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap))
    (g_et : c'.source.object ⟶ c.source.object)
    (r_et : c'.target.object ⟶ c.target.object)
    (sq : IsPullback c'.schemeMap
      (dmEtaleChartMap (W := c.source) (W' := c'.source) g_et)
      (dmEtaleChartMap (W := c.target) (W' := c'.target) r_et)
      c.schemeMap) :
    let gBase := dmEtaleChartMap (W := c.source) (W' := c'.source) g_et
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
    ∀ {T₁ T₂ : c'.site} (f : T₁ ⟶ T₂) (z : M.val.obj (op T₂)),
      N.val.map f.op (P T₂ z) = P T₁ (M.val.map f.op z) := by
    intro gBase M N P
    intro T₁ T₂ f z
    let fc := etaleChartPushMap c'.source c.source g_et f
    let θ₁ := etaleChartPushIso c'.source c.source g_et T₁
    let θ₂ := etaleChartPushIso c'.source c.source g_et T₂
    have hθ : θ₁.inv ≫ (relativeChartSiteFunctor c'.source.object).map f =
        (relativeChartSiteFunctor c.source.object).map fc ≫ θ₂.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← etaleChartPushIso_naturality,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hdm : (dmConormalModule i hX hF).val.map θ₁.inv.op (M.val.map f.op z) =
        (dmConormalModule i hX hF).val.map ((relativeChartSiteFunctor c.source.object).map fc).op
          ((dmConormalModule i hX hF).val.map θ₂.inv.op z) := by
      refine (PresheafOfModules.map_comp_apply (dmConormalModule i hX hF).val
        ((relativeChartSiteFunctor c'.source.object).map f).op θ₁.inv.op z).symm.trans ?_
      rw [← op_comp, hθ, op_comp, PresheafOfModules.map_comp_apply]
    apply ULift.ext
    refine (etaleModuleRealization_map_down_eq _ _ _ _ _ f (P T₂ z)).trans ?_
    have heq := congrArg ULift.down (PresheafOfModules.naturality_apply e.hom.val fc.op
      ((dmConormalModule i hX hF).val.map θ₂.inv.op z))
    rw [etaleModuleRealization_map_down_eq] at heq
    dsimp only [P]
    rw [hdm]
    erw [heq]
    exact bigSectionsRestrict_transition_map gBase (conormalCartesianMap sq) _ _
      (dmEtaleChartMap_etaleChartPushMap c'.source c.source g_et f)
      (schemeChartToBase_etaleChartPush c'.source c.source g_et T₁)
      (schemeChartToBase_etaleChartPush c'.source c.source g_et T₂) _

end HodgeAtoms.Stack
