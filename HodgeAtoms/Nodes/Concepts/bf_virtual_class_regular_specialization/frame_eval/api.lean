module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The scheme arrow evaluated by a chart is its evaluation arrow. -/
theorem regularSpecialization_frameEval {X : StackInGroupoids.{0}} {A B : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack B) X) (f : A ⟶ B) :
    (map t).map (schemeStackHomT A (𝟙 A ≫ f)) = evalArrow t f := by
  have h : schemeStackHomT A (𝟙 A ≫ f) = schemeStackHomT A f := by
    apply schemeStack_arrow_ext
    rw [schemeStackHomT_base, schemeStackHomT_base, Category.id_comp]
  rw [h, schemeStackHomT_def]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp [evalArrow, Pseudofunctor.CoGrothendieck.map_map_fiber]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _
end HodgeAtoms.Stack
