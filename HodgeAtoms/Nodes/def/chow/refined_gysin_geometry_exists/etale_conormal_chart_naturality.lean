module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.dm_conormal_chart_pull
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_conormal_pullback_aux
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_bundle_chart_transition
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Étale chart naturality for `dmConormalModule` vs `stackFiniteLocallyFree_dual`

Given a Cartesian morphism `(g_et, r_et)` of Cartesian charts `c' ⟶ c` of a closed immersion
`i : Y' ⟶ Y` of Deligne–Mumford stacks with flat target map, and a global identification of
`dmConormalModule i` with `stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)`,
the extracted scheme-level conormal isomorphisms `q_c : (N.pullback u).dual.obj ≅ c.schemeMap.conormal.obj`
commute with `stackFiniteLocallyFree_trans` and `Stack.conormalCartesianMap`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Combining the left, middle, and right chart-naturality squares: for a Cartesian morphism
`(g_et, r_et)` of Cartesian charts `c' ⟶ c` with flat target map, the scheme-level module
isomorphisms extracted from a global isomorphism `dmConormalModule i ≅ toEtale (dual N)` commute
with `stackFiniteLocallyFree_trans` and `conormalCartesianMap`. -/
theorem dmConormal_flf_chart_naturality {Y' Y : StackInGroupoids.{u}}
    (hY' : IsDeligneMumford Y') (hY : IsDeligneMumford Y)
    {i : StackInGroupoids.Hom Y' Y} (hi : Stack.IsClosedImmersion i)
    (N : StackFiniteLocallyFreeModule Y')
    (hNcon : (SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y'.toSchPseudofunctor).inv).obj
        (dmConormalModule i hY hY') ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))
    (c' c : RelativeDifferentialChart (f := i) (hX := hY') (hY := hY))
    [AlgebraicGeometry.IsClosedImmersion c'.schemeMap]
    [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
    (e' : (relativeChartRestriction c'.source.object).obj (dmConormalModule i hY hY') ≅
      etaleModuleRealization c'.source.object.V c'.source.U c'.source.chart.hom
        c'.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c'.schemeMap))
    (he' : IsDmConormalChartComparison c' e')
    (e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hY hY') ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap))
    (he : IsDmConormalChartComparison c e)
    (g_et : c'.source.object ⟶ c.source.object)
    (r_et : c'.target.object ⟶ c.target.object)
    (hsq : ((sectionPairFunctor i hY hY').map r_et).hom.app (op c'.source.object) c'.square =
      ((sectionPairFunctor i hY hY').obj c.target.object).obj.map g_et.op c.square)
    (sq : IsPullback c'.schemeMap
      (dmEtaleChartMap (W := c.source) (W' := c'.source) g_et)
      (dmEtaleChartMap (W := c.target) (W' := c'.target) r_et)
      c.schemeMap)
    [Flat (dmEtaleChartMap (W := c.target) (W' := c'.target) r_et)] :
    let M := stackFiniteLocallyFree_dual N
    let e_global := restrictScalarsIso_of_inv (structureSheafComparison_gen Y'.toSchPseudofunctor) hNcon
    let u' := etaleElemToCoGroth c'.source.object (etaleChartInitElem c'.source)
    let u := etaleElemToCoGroth c.source.object (etaleChartInitElem c.source)
    let φ_c := (stackFLF_chartRealizationIso hY' M c.source).symm ≪≫
      (relativeChartRestriction c.source.object).mapIso e_global ≪≫ e
    let φ_c' := (stackFLF_chartRealizationIso hY' M c'.source).symm ≪≫
      (relativeChartRestriction c'.source.object).mapIso e_global ≪≫ e'
    let q_c := etaleRealizationToSchemeIso c.source.object.V c.source.U c.source.chart
      (M.pullback u).obj c.schemeMap.conormal.obj
      ((M.pullback u).obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u).property)
      (conormalSheaf_isQuasicoherent c.schemeMap) φ_c
    let q_c' := etaleRealizationToSchemeIso c'.source.object.V c'.source.U c'.source.chart
      (M.pullback u').obj c'.schemeMap.conormal.obj
      ((M.pullback u').obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u').property)
      (conormalSheaf_isQuasicoherent c'.schemeMap) φ_c'
    let gBase : c'.source.U ⟶ c.source.U := dmEtaleChartMap (W := c.source) (W' := c'.source) g_et
    let gArr := etaleChartBaseArrow c'.source c.source g_et
    have hgbase : gArr.base = gBase :=
      (etaleChartBaseArrow_base c'.source c.source g_et).trans (Category.id_comp _)
    let τ : (Scheme.Modules.pullback gBase).obj (M.pullback u).obj ⟶ (M.pullback u').obj :=
      (Scheme.Modules.pullbackCongr hgbase.symm).hom.app (M.pullback u).obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj gArr.base (M.pullback u)).symm ≫
        (stackFiniteLocallyFree_trans M gArr).hom.hom
    (Scheme.Modules.pullback gBase).map q_c.hom ≫ Stack.conormalCartesianMap sq = τ ≫ q_c'.hom := by
  intro M e_global u' u φ_c φ_c' q_c q_c' gBase gArr hgbase τ
  refine etaleRealizationToSchemeIso_transition c'.source c.source g_et
    (M.pullback u).obj c.schemeMap.conormal.obj (M.pullback u').obj c'.schemeMap.conormal.obj
    _ _ _ _ φ_c φ_c' τ (Stack.conormalCartesianMap sq) ?_
  intro T' T_c g q' q h x
  let θ := etaleChartPushIso c'.source c.source g_et T'
  let hq : q' ≫ gBase = q := h.symm
  let x_c := (stackFLF_chartRealizationIso hY' M c.source).inv.val.app (op T_c)
    (ULift.up x)
  have hx_c : (stackFLF_chartRealizationIso hY' M c.source).hom.val.app (op T_c) x_c =
      ULift.up x :=
    congrArg (fun η => η.val.app (op T_c) (ULift.up x))
      (stackFLF_chartRealizationIso hY' M c.source).inv_hom_id
  have hRight := isDmConormalChartComparison_pull hi c' c e' he' e he g_et r_et hsq sq T'
    (e_global.hom.val.app (op (c.inStack T_c)) x_c)
  have hMid : (dmConormalModule i hY hY').val.map θ.hom.op
        (e_global.hom.val.app (op (c.inStack T_c)) x_c) =
      e_global.hom.val.app (op (c'.inStack T'))
        ((stackFiniteLocallyFree_toEtale M).val.map θ.hom.op x_c) :=
    (PresheafOfModules.naturality_apply e_global.hom.val θ.hom.op x_c).symm
  have hLeft := stackFLF_chartRealizationIso_pull hY' M c'.source c.source g_et T' x_c
  dsimp only at hLeft
  rw [hx_c] at hLeft
  have hLeft_inv : (stackFLF_chartRealizationIso hY' M c'.source).inv.val.app (op T')
      (ULift.up (((Scheme.Modules.pullback q').map τ).app ⊤
        (((Scheme.Modules.pullbackComp q' gBase).inv.app (M.pullback u).obj).app ⊤
          (((Scheme.Modules.pullbackCongr hq.symm).hom.app (M.pullback u).obj).app ⊤
            x)))) =
      (stackFiniteLocallyFree_toEtale M).val.map θ.hom.op x_c := by
    have hUL : ULift.up (((Scheme.Modules.pullback q').map τ).app ⊤
        (((Scheme.Modules.pullbackComp q' gBase).inv.app (M.pullback u).obj).app ⊤
          (((Scheme.Modules.pullbackCongr hq.symm).hom.app (M.pullback u).obj).app ⊤
            x))) =
        (stackFLF_chartRealizationIso hY' M c'.source).hom.val.app (op T')
          ((stackFiniteLocallyFree_toEtale M).val.map θ.hom.op x_c) :=
      ULift.ext hLeft.symm
    rw [hUL]
    exact congrArg (fun η => η.val.app (op T') ((stackFiniteLocallyFree_toEtale M).val.map θ.hom.op x_c))
      (stackFLF_chartRealizationIso hY' M c'.source).hom_inv_id
  refine hRight.symm.trans ?_
  rw [hMid]
  exact congrArg (fun z => (e'.hom.val.app (op T')
      (e_global.hom.val.app (op (c'.inStack T')) z)).down) hLeft_inv.symm

end HodgeAtoms.Stack
