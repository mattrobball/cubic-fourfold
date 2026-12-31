module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift map)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem totalStackMorphism_comp_comparison
    {C : Type*} [Category* C]
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,2}}
    {P Q : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{1,2}} (f : P ⟶ Q) :
    Pseudofunctor.CoGrothendieck.map (totalStackMorphism f) ⋙ totalStackComparison Q =
      totalStackComparison P ⋙ Pseudofunctor.CoGrothendieck.map f := by
  refine CategoryTheory.Functor.ext (fun a => rfl) ?_
  intro a b m
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (totalStackComparison Q).map
      ((Pseudofunctor.CoGrothendieck.map (totalStackMorphism f)).map m) =
    (Pseudofunctor.CoGrothendieck.map f).map ((totalStackComparison P).map m)
  have hprecQ {T : C} {e e' : (totalStack Q).obj ⟨op T⟩} (k : e ⟶ e') :
      (coGrothendieckPrecomp (ι X T) Q).map k = (forgetComp Q (ι X T)).map k := by
    rw [coGrothendieckPrecomp_map]
    rfl
  have hprecP {T : C} {e e' : (totalStack P).obj ⟨op T⟩} (k : e ⟶ e') :
      (coGrothendieckPrecomp (ι X T) P).map k = (forgetComp P (ι X T)).map k := by
    rw [coGrothendieckPrecomp_map]
    rfl
  rw [totalStackComparison_factor Q
      ((Pseudofunctor.CoGrothendieck.map (totalStackMorphism f)).map m),
    totalStackComparison_factor P m]
  change (coGrothendieckPrecomp (ι X a.base) Q).map
      (((totalStackMorphism f).app ⟨op a.base⟩).toFunctor.map m.fiber ≫
        ((totalStackMorphism f).naturality m.base.op.toLoc).hom.toNatTrans.app b.fiber) ≫
      cartesianLift (F := Q)
        ((((totalStackMorphism f).app ⟨op b.base⟩).toFunctor.obj b.fiber).fiber)
        (cartesianLift (F := X) b.fiber.base m.base) =
    (Pseudofunctor.CoGrothendieck.map f).map
      ((coGrothendieckPrecomp (ι X a.base) P).map m.fiber ≫
        cartesianLift (F := P) b.fiber.fiber (cartesianLift (F := X) b.fiber.base m.base))
  rw [Functor.map_comp, Functor.map_comp]
  have h₁ :
      (coGrothendieckPrecomp (ι X a.base) Q).map
          (((totalStackMorphism f).app ⟨op a.base⟩).toFunctor.map m.fiber) =
        (Pseudofunctor.CoGrothendieck.map f).map
          ((coGrothendieckPrecomp (ι X a.base) P).map m.fiber) := by
    rw [hprecQ, totalStackMorphism_app_map (α := f) a.base m.fiber, hprecP]
  have h₂ :
      (coGrothendieckPrecomp (ι X a.base) Q).map
          (((totalStackMorphism f).naturality m.base.op.toLoc).hom.toNatTrans.app b.fiber) ≫
        cartesianLift (F := Q)
          ((((totalStackMorphism f).app ⟨op b.base⟩).toFunctor.obj b.fiber).fiber)
          (cartesianLift (F := X) b.fiber.base m.base) =
      (Pseudofunctor.CoGrothendieck.map f).map
        (cartesianLift (F := P) b.fiber.fiber (cartesianLift (F := X) b.fiber.base m.base)) := by
    rw [hprecQ]
    exact totalStackMorphism_naturality_app (α := f) (f := m.base) (e := b.fiber)
  rw [Category.assoc, h₁, h₂]

end HodgeAtoms.Stack
