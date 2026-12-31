module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

/-- A chart arrow over a composite is the arrow to the intermediate
test followed by the chart arrow of its identity point. -/
theorem bigJFixed_chart_composite {T S U : Scheme.{0}} {D : StackInGroupoids.{0}}
    (d : StackInGroupoids.Hom (schemeStack T) D) (f : S ⟶ T) (r : U ⟶ S) :
    (CoGrothendieck.map d).map (nodeChartArrow (r ≫ f)) =
      (CoGrothendieck.map ((schemeStackMap f).vcomp d)).map (nodeChartArrow r) ≫
        (CoGrothendieck.map d).map (nodeChartArrow (𝟙 S ≫ f)) := by
  have : CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨op U⟩) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have ht : nodeChartArrow (r ≫ f) =
      (CoGrothendieck.map (schemeStackMap f)).map (nodeChartArrow r) ≫
        nodeChartArrow (𝟙 S ≫ f) := by
    refine CoGrothendieck.Hom.ext _ _ ?_ (Subsingleton.elim _ _)
    change (nodeChartArrow (r ≫ f)).base = (nodeChartArrow r).base ≫ (nodeChartArrow (𝟙 S ≫ f)).base
    rw [nodeChartArrow_base,
      nodeChartArrow_base, nodeChartArrow_base, Category.id_comp]
  rw [ht,CategoryTheory.Functor.map_comp]
  apply congrArg (· ≫ _)
  let g : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor := schemeStackMap f
  let h : (schemeStack T).toSchPseudofunctor ⟶ D.toSchPseudofunctor := d
  have he := (CoGrothendieck.mapCompIso g h).hom.naturality (nodeChartArrow r)
  change (CoGrothendieck.map (g ≫ h)).map (nodeChartArrow r) ≫ eqToHom rfl =
    eqToHom rfl ≫ (CoGrothendieck.map h).map ((CoGrothendieck.map g).map (nodeChartArrow r)) at he
  rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp] at he
  exact he.symm
end HodgeAtoms.Stack
