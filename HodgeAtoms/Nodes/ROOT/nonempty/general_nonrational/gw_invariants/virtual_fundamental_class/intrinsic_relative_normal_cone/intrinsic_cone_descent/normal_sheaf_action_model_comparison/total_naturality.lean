module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api

public noncomputable section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem normalTotalNaturality {C : Type 1} [Category.{0} C]
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
    {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    (α : P ⟶ Q) :
    Nonempty (map (totalStackMorphism α) ⋙ totalStackComparison Q ≅
      totalStackComparison P ⋙ map α) := by
  refine ⟨NatIso.ofComponents (fun _ => Iso.refl _) ?_⟩
  intro x y f
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Functor.comp_map]
  rw [totalStackComparison_factor P f, Functor.map_comp]
  rw [totalStackComparison_factor Q ((map (totalStackMorphism α)).map f)]
  conv_lhs => dsimp only [Pseudofunctor.CoGrothendieck.map]
  have hP : (coGrothendieckPrecomp (ι X x.base) P).map f.fiber =
      (_root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.forgetComp P (ι X x.base)).map f.fiber := rfl
  rw [hP]
  rw [← totalStackMorphism_app_map α x.base f.fiber]
  rw [← totalStackMorphism_naturality_app α f.base y.fiber]
  rw [← Category.assoc]
  rw [← Functor.map_comp]
  rfl

end HodgeAtoms.Stack
