module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

theorem nodeChartTransport {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T U S : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D) (u : U ⟶ T)
    {x y : (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩} (β : x ⟶ y)
    {w : D.toSchPseudofunctor.obj ⟨op S⟩}
    (θ : w ⟶ fib[(schemeStackMap u).vcomp d,⟨op S⟩].obj x) :
    (m.familyMap (fib[a,⟨op S⟩].map (θ ≫ fib[(schemeStackMap u).vcomp d,⟨op S⟩].map β))).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow (y.down.as ≫ u)))) =
    (m.familyMap (fib[a,⟨op S⟩].map θ)).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow (x.down.as ≫ u)))) := by
  have : CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨op S⟩) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have h := IsDiscrete.eq_of_hom β
  subst y
  rw [Subsingleton.elim β (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.Stack
