module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_conormal_chart_naturality_hom
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_transition_base_hom
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom_epi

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

/-- A map from the étale module of the dual of `N` to the conormal module gives simultaneous scheme
morphisms on Cartesian étale charts, compatible with any presentation of a chart arrow. -/
theorem exists_etale_normal_comparisons_hom_epi {Y' Y : StackInGroupoids.{u}}
    (hY' : IsDeligneMumford Y') (hY : IsDeligneMumford Y)
    {i : StackInGroupoids.Hom Y' Y} (hi : Stack.IsClosedImmersion i)
    (N : StackFiniteLocallyFreeModule Y')
    (p : (SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y'.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶
      dmConormalModule i hY hY') [Epi p] :
    ∃ q : ∀ (c : RelativeDifferentialChart (f := i) (hX := hY') (hY := hY))
        (_ : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap],
        (N.pullback (etaleElemToCoGroth c.source.object (etaleChartInitElem c.source))).dual.obj ⟶
          c.schemeMap.conormal.obj,
    (∀ (c : RelativeDifferentialChart (f := i) (hX := hY') (hY := hY))
        (hc : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap],
        Epi (q c hc)) ∧
    (∀ (c : RelativeDifferentialChart (f := i) (hX := hY') (hY := hY))
        (hc : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap],
      let M := stackFiniteLocallyFree_dual N
      let u := etaleElemToCoGroth c.source.object (etaleChartInitElem c.source)
      let e := (existsUnique_isDmConormalChartComparison hi c hc).exists.choose
      q c hc = etaleRealizationToSchemeHom c.source.object.V c.source.U c.source.chart
      (M.pullback u).obj c.schemeMap.conormal.obj
      ((M.pullback u).obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u).property)
      (conormalSheaf_isQuasicoherent c.schemeMap)
      ((stackFLF_chartRealizationIso hY' M c.source).inv ≫
        (relativeChartRestriction c.source.object).map p ≫ e.hom)) ∧
    ∀ (c' c : RelativeDifferentialChart (f := i) (hX := hY') (hY := hY))
      (hc' : IsDmCartesianChart c') (hc : IsDmCartesianChart c)
      [AlgebraicGeometry.IsClosedImmersion c'.schemeMap]
      [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
      (f : c'.source.object ⟶ c.source.object) (r : c'.target.object ⟶ c.target.object)
      (_ : ((sectionPairFunctor i hY hY').map r).hom.app (op c'.source.object) c'.square =
        ((sectionPairFunctor i hY hY').obj c.target.object).obj.map f.op c.square)
      (a : etaleElemToCoGroth c'.source.object (etaleChartInitElem c'.source) ⟶
        etaleElemToCoGroth c.source.object (etaleChartInitElem c.source))
      (b : c'.target.U ⟶ c.target.U)
      (_ : etaleChartBaseArrow c'.source c.source f = a)
      (_ : dmEtaleChartMap (W := c.target) (W' := c'.target) r = b)
      (sq : IsPullback c'.schemeMap a.base b c.schemeMap),
      (Scheme.Modules.pullback a.base).map (q c hc) ≫ conormalCartesianMap sq =
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫ (q c' hc') := by
  let M := stackFiniteLocallyFree_dual N
  refine ⟨fun c hc inst => ?_, ?_, ?_, ?_⟩
  · let u := etaleElemToCoGroth c.source.object (etaleChartInitElem c.source)
    let e := (existsUnique_isDmConormalChartComparison hi c hc).exists.choose
    exact etaleRealizationToSchemeHom c.source.object.V c.source.U c.source.chart
      (M.pullback u).obj c.schemeMap.conormal.obj
      ((M.pullback u).obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u).property)
      (conormalSheaf_isQuasicoherent c.schemeMap)
      ((stackFLF_chartRealizationIso hY' M c.source).inv ≫
        (relativeChartRestriction c.source.object).map p ≫ e.hom)
  · intro c hc inst
    haveI : Epi ((relativeChartRestriction c.source.object).map p) :=
      epi_relativeChartRestriction_map hY' c.source.object p
    exact etaleRealizationToSchemeHom_epi_of_epi c.source.chart _ _ _
  · intro c hc inst
    rfl
  · intro c' c hc' hc _ _ f r hcomm a b hf hr sq
    have he := (etaleChartBaseArrow_base c'.source c.source f).trans (Category.id_comp _)
    have hg := he.symm.trans (congrArg (fun l => l.base) hf)
    have sq' : IsPullback c'.schemeMap
        (dmEtaleChartMap (W := c.source) (W' := c'.source) f)
        (dmEtaleChartMap (W := c.target) (W' := c'.target) r) c.schemeMap := by
      rw [hg, hr]
      exact sq
    let _ := etale_dmEtaleChartMap (W := c.target) (W' := c'.target) r
    have h := dmConormal_flf_chart_naturality_hom hY' hY hi N p c' c
      _ (existsUnique_isDmConormalChartComparison hi c' hc').exists.choose_spec
      _ (existsUnique_isDmConormalChartComparison hi c hc).exists.choose_spec f r hcomm sq'
    dsimp only at h
    rw [Category.assoc, Category.assoc] at h
    exact conormal_transition_of_base_eq_hom N _ _ hf hg hr sq sq' he h

end HodgeAtoms.Stack
