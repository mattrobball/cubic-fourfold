module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_module_restriction_composition

/-!
# The chart-realization restriction map of a composite arrow

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealizationRestrictionComposition` (stated there over `Spec ℂ` at
universe 0; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The restriction map selected for a composite chart arrow equals the composite of the selected
restriction maps. -/
@[blueprint "def.stack_layer.users.obstruction_theory.restriction_composition"]
theorem chartRealizationRestrictionComposition (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A B C : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) (k : B ⟶ C) :
    chartRealizationRestriction X Z g N hN A C (f ≫ k) =
      chartRealizationRestriction X Z g N hN A B f ≫
        chartRealizationRestriction X Z g N hN B C k := by
  let gT : (ofAlgSpace X).toSchPseudofunctor.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let pA := schemeChartToBase A.unop gT
  let pB := schemeChartToBase B.unop gT
  let pC := schemeChartToBase C.unop gT
  let hAB : B.unop.U ⟶ A.unop.U :=
    AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom)
  let hBC : C.unop.U ⟶ B.unop.U :=
    AlgSpace.ofScheme.preimage (C.unop.chart.inv ≫ k.unop.hom.φ ≫ B.unop.chart.hom)
  let hAC : C.unop.U ⟶ A.unop.U :=
    AlgSpace.ofScheme.preimage (C.unop.chart.inv ≫ (f ≫ k).unop.hom.φ ≫ A.unop.chart.hom)
  have hABbase : hAB ≫ pA = pB :=
    chartRealizationRestrictionBaseCompatibility _ Z A B f gT
  have hBCbase : hBC ≫ pB = pC :=
    chartRealizationRestrictionBaseCompatibility _ Z B C k gT
  have hACbase : hAC ≫ pA = pC :=
    chartRealizationRestrictionBaseCompatibility _ Z A C (f ≫ k) gT
  have hcharts : hAC = hBC ≫ hAB := by
    simpa only [dmEtaleChartMap_def] using schemeChartMapComposition X A B C f k
  have hscheme :=
    @schemeModuleRestrictionComposition A.unop.U B.unop.U C.unop.U Z
      hAB hBC hAC pA pB pC hABbase hBCbase hACbase hcharts N
  ext s
  change (chartRealizationRestriction X Z g N hN A C (f ≫ k)).hom s =
    (chartRealizationRestriction X Z g N hN B C k).hom
      ((chartRealizationRestriction X Z g N hN A B f).hom s)
  apply (Equiv.injective (Equiv.cast
    (chartRealizationFibreCarrier X Z g N hN C)))
  rw [chartRealizationRestrictionFormula X Z g N hN A C (f ≫ k) s,
    chartRealizationRestrictionFormula X Z g N hN B C k
      ((chartRealizationRestriction X Z g N hN A B f).hom s),
    chartRealizationRestrictionFormula X Z g N hN A B f s]
  exact hscheme (cast (chartRealizationFibreCarrier X Z g N hN A) s)

end HodgeAtoms.Stack
