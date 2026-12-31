module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_closure
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_surj_conormal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_surj_module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.graph_iso

/-!
# The canonical chart comparison of the conormal module

The restriction of the conormal module of a closed immersion of stacks to a chart is the étale
realization of the conormal sheaf of the chart, by a unique canonical isomorphism.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

local notation3 (prettyPrint := false) "Mc " c:max =>
  CategoryTheory.Functor.obj
    (relativeChartRestriction (RelativeDifferentialChart.source c).object)
    (dmConormalModule i hX hF)

local notation3 (prettyPrint := false) "Nc " c:max =>
  etaleModuleRealization (RelativeDifferentialChart.source c).object.V
    (RelativeDifferentialChart.source c).U (RelativeDifferentialChart.source c).chart.hom
    (Scheme.Hom.conormal (RelativeDifferentialChart.schemeMap c)).obj
    (conormalSheaf_isQuasicoherent (RelativeDifferentialChart.schemeMap c))

/-- On a Cartesian chart `i_U : U_F ⟶ U` the restriction of `C_{F/X}` is canonically the étale
realization of the conormal sheaf `I_U/I_U²`. -/
@[blueprint "dm_conormal_module_chart_comparison"]
theorem existsUnique_isDmConormalChartComparison (hi : Stack.IsClosedImmersion i) (c : Chart)
    (hc : IsDmCartesianChart c) [IsClosedImmersion c.schemeMap] :
    ∃! e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
        etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
          c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap),
      IsDmConormalChartComparison c e := by
  have glued : ∃! e : Mc c ≅ Nc c, ∀ (T : c.site) (y : (Mc c).val.obj (op T))
      (n : (Nc c).val.obj (op T)), IsDmConormalGraph c T y n → e.hom.val.app (op T) y = n := by
    refine sheafOfModules_existsUnique_iso_of_graph (Mc c) (Nc c)
      (fun T y n => IsDmConormalGraph c T y n) ?_ ?_ ?_ ?_ ?_ ?_
    -- Each hypothesis binds its variables first, so that the two sheaves are never unfolded.
    · intro T T' f y n h
      with_reducible exact isDmConormalGraph_map c f y n h
    · intro T y y' n n' h h'
      refine ⟨⊤, GrothendieckTopology.top_mem _ _, ?_⟩
      intro T' f _
      have hadd := isDmConormalGraph_add c T y y' n n' h h'
      with_reducible exact isDmConormalGraph_map c f (y + y') (n + n') hadd
    · intro T y n r h
      with_reducible exact isDmConormalGraph_smul c hi T r y n h
    · intro T y n h
      with_reducible exact isDmConormalGraph_eq_zero_iff c hi T y n h
    · intro T y
      with_reducible exact exists_isDmConormalGraph_module c hi T y
    · intro T n
      with_reducible exact exists_isDmConormalGraph_conormal c hi T n
  obtain ⟨e, he, huniq⟩ := glued
  refine ⟨e, ?_, fun e' he' => huniq e' fun T y n h => ?_⟩
  · refine (isDmConormalChartComparison_iff c e).mpr ?_
    intro T W π a ha w s x hx
    refine he T _ _ (isDmConormalGraph_of_pair c T _ _ ?_)
    exact (isDmConormalLocalPair_iff c T _ _).mpr ⟨W, π, a, s, x, ha, hx, rfl, fun _ => rfl⟩
  · obtain ⟨S, hS, hrel⟩ := (isDmConormalGraph_iff c T y n).mp h
    refine (Nc c).isSheaf.isSeparated T S hS _ _ (fun T' g hg => ?_)
    have hr := (isDmConormalRelated_iff c T' _ _).mp (hrel g hg)
    obtain ⟨W, π, a, s, x, ha, hx, hcl, hn⟩ := (isDmConormalLocalPair_iff c T' _ _).mp hr
    have w := dmChartPairMap_comp_eq c T' W π a ha
    have h1 := (isDmConormalChartComparison_iff c e').mp he' T' W π a ha w s x hx
    rw [hcl] at h1
    have h2 : e'.hom.val.app (op T') ((Mc c).val.map g.op y) = (Nc c).val.map g.op n :=
      h1.trans (ULift.down_injective (hn w))
    exact (PresheafOfModules.naturality_apply e'.hom.val g.op y).symm.trans h2

end HodgeAtoms
