module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

local notation "induced(" T ")" =>
  Pseudofunctor.CoGrothendieck.map
    (Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (ι X T))) α)

set_option backward.isDefEq.respectTransparency false in
/-- Single-arrow transport of the restriction comparison to the total
Grothendieck category: the fibre functor over `U` applied to the restriction
comparison of `f`, followed by the cartesian lift of `f`, equals the functor
`CoGrothendieck.map α` applied to the cartesian lift of `f` in the `P`-story. -/
@[blueprint "total_stack_morphism_restriction_app_lift"]
theorem totalStackMorphism_restriction_app_lift
    {T U : C} (f : U ⟶ T) (e : (totalStack P).obj ⟨op T⟩) :
    (coGrothendieckPrecomp (ι X U) Q).map (totalStackMorphismRestrictionApp α f e).hom ≫
      cartesianLift (F := Q) ((induced(T).obj e).fiber)
        (cartesianLift ((induced(T).obj e).base) f) =
    (Pseudofunctor.CoGrothendieck.map α).map
      (cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base f)) := by
  have h := (Pseudofunctor.CoGrothendieck.eq_ι_map_comp_cartesianLift
    ((Pseudofunctor.CoGrothendieck.map α).map
      (cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base f)))).symm
  refine Eq.trans ?_ h
  congr 1
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [Pseudofunctor.CoGrothendieck.map_map_cartesianLift_fiber]
    rw [coGrothendieckPrecomp_map_fiber]
    dsimp only [totalStackMorphismRestrictionApp, Pseudofunctor.CoGrothendieck.ι]
    simp [Pseudofunctor.comp_mapId, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans,
      eqToHom_app, Category.assoc]
    rfl

end HodgeAtoms.Stack
