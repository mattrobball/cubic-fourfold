module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_comp_id_identity_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


set_option backward.isDefEq.respectTransparency false in
/-- Comparison for the identity scheme chart with its action on the differentials
of represented functions, expressed using the original scheme morphism. -/
theorem identityChart_differentialComparison {S P : Scheme.{u}} (π : P ⟶ S) :
    let src := (schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))
    let D := sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap π)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford P)).structureMap
    ∃ e : (relativeChartRestriction src.object).obj D.1 ≅
        etaleModuleRealization src.object.V P src.chart.hom
          (schemeDifferentialPair π).1 (schemeDifferentialPair_isQuasicoherent π),
      ∀ (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object))
          (a : globalFunctions T.object.V.obj),
        let U := (relativeChartSiteFunctor src.object).obj T
        e.hom.val.app (op T) (D.2.d (X := op U)
          ((toSheafify _ (structurePresheaf (schemeStack P).toSchPseudofunctor)).app (op U) a)) =
          ordinaryChartDerivationValue src.chart π T (schemeChartToBase_etale src.chart T) a := by
  intro src D
  let hS : IsDeligneMumford (schemeStack S) := schemeStack_isDeligneMumford S
  let hP : IsDeligneMumford (schemeStack P) := schemeStack_isDeligneMumford P
  let tgt := (schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))
  obtain ⟨sq, hsq⟩ := ordinarySchemeEtaleDegreeZeroComparisonIdChartSquare π
  let relChart : RelativeDifferentialChart (f := schemeStackMap π) (hX := hP) (hY := hS) :=
    { source := src, target := tgt, square := sq }
  have hMapEq : relChart.schemeMap = π := by
    apply yoneda.map_injective
    rw [RelativeDifferentialChart.schemeMap, relativeChartMap_yonedaMap, hsq]
    change 𝟙 (yoneda.obj P) ≫ yoneda.map π ≫ 𝟙 (yoneda.obj S) = yoneda.map π
    rw [Category.id_comp, Category.comp_id]
  obtain ⟨eDiff, hd⟩ :=
    etaleDifferentialPair_chartComparison_exists (f := schemeStackMap π) (hX := hP) (hY := hS) relChart
  suffices ∀ q : P ⟶ S, relChart.schemeMap = q →
    ∃ e : (relativeChartRestriction src.object).obj D.1 ≅
        etaleModuleRealization src.object.V P src.chart.hom
          (schemeDifferentialPair q).1 (schemeDifferentialPair_isQuasicoherent q),
      ∀ (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object))
          (a : globalFunctions T.object.V.obj),
        let U := (relativeChartSiteFunctor src.object).obj T
        e.hom.val.app (op T) (D.2.d (X := op U)
          ((toSheafify _ (structurePresheaf (schemeStack P).toSchPseudofunctor)).app (op U) a)) =
          ordinaryChartDerivationValue src.chart q T (schemeChartToBase_etale src.chart T) a from this π hMapEq
  intro q hq
  subst q
  exact ⟨eDiff, fun T a => hd T a⟩

end HodgeAtoms.Stack
