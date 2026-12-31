module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-!
# Maps of étale charts into a Cartesian chart
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- The functor of points of the map of chart schemes of an étale arrow. -/
theorem yoneda_map_dmEtaleChartMap {Z : StackInGroupoids.{u}}
    {V W : SchemeChartEtaleObjectData Z.toSchPseudofunctor} (t : V.object ⟶ W.object) :
    yoneda.map (dmEtaleChartMap t) = V.chart.inv.hom ≫ t.φ.hom ≫ W.chart.hom.hom := by
  rw [dmEtaleChartMap_def]
  exact congrArg (fun f => f.hom)
    (AlgSpace.ofScheme.map_preimage (V.chart.inv ≫ t.φ ≫ W.chart.hom))

/-- A map from an étale chart of the source stack to the target of a Cartesian chart, compatible with the
morphism of stacks, factors through the source of the Cartesian chart by an arrow of the étale site. -/
theorem IsDmCartesianChart.exists_chart_lift {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)} (hc : IsDmCartesianChart c)
    (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (s : ((sectionPairFunctor i hX hF).obj c.target.object).obj.obj (op V.object)) :
    ∃ t : V.object ⟶ c.source.object,
      dmEtaleChartMap t ≫ c.schemeMap = relativeChartMap i hF hX V c.target s := by
  obtain ⟨v, α, β, -⟩ := exists_lift_of_withCell hc.isTwoCartesianWithCell
    (X := (ofAlgSpace V.object.V).toSchPseudofunctor) V.object.v (ofPresheafHom s.1.hom) s.2.symm
  obtain ⟨φ, rfl⟩ := Pseudofunctor.exists_eq_ofPresheafMap v
  have hφ : φ ≫ c.square.1.hom = s.1.hom := by
    have h := homOfStrongTrans_functorial.2.2 β
    ext T x
    exact congr($(h).app T x)
  let t : V.object ⟶ c.source.object := ⟨⟨φ⟩, α.symm⟩
  refine ⟨t, yoneda.map_injective ?_⟩
  have e : c.source.chart.hom.hom ≫ c.source.chart.inv.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) c.source.chart.hom_inv_id
  rw [Functor.map_comp, yoneda_map_dmEtaleChartMap, relativeChartMap_yonedaMap,
    relativeChartMap_yonedaMap, ← hφ]
  change (V.chart.inv.hom ≫ φ ≫ c.source.chart.hom.hom) ≫ c.source.chart.inv.hom ≫
    c.square.1.hom ≫ c.target.chart.hom.hom =
      V.chart.inv.hom ≫ (φ ≫ c.square.1.hom) ≫ c.target.chart.hom.hom
  simp only [Category.assoc]
  exact congrArg (fun m => V.chart.inv.hom ≫ φ ≫ m)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ c.square.1.hom ≫ c.target.chart.hom.hom) e).trans
        (Category.id_comp _)))

end HodgeAtoms
