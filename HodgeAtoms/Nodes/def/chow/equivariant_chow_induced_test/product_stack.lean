module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

/-- The 2-fibre product of the identity-label restrictions of coherent `G`-actions
on fppf slice stacks is an fppf slice stack (groupoid-valued and an fppf stack). -/
theorem coherentActionTwoFibreProduct_isFppfSliceStack (G : Grp (Over S))
    (X₀ X₁ X₂ : FppfSliceStack S)
    (A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₀.val)
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₁.val)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₂.val)
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let W_val := TauCeti.Stack.twoFiberProduct.{u + 1, u} (J.whiskerLeft f) (J.whiskerLeft g)
    (∀ U : (Over S)ᵒᵖ, IsGroupoid (W_val.obj ⟨U⟩)) ∧
      W_val.IsStack (Scheme.fppfTopology.over S) := by
  intro J W_val
  have h₁ (V : (Over S)ᵒᵖ) : IsGroupoid ((J.comp A₁.action).obj ⟨V⟩) := by
    dsimp only [J]
    erw [A₁.restrict]
    exact X₁.property.1 V
  have h₂ (V : (Over S)ᵒᵖ) : IsGroupoid ((J.comp A₂.action).obj ⟨V⟩) := by
    dsimp only [J]
    erw [A₂.restrict]
    exact X₂.property.1 V
  have s₀ : (J.comp A₀.action).IsStack (Scheme.fppfTopology.over S) := by
    dsimp only [J]
    erw [A₀.restrict]
    exact X₀.property.2
  have s₁ : (J.comp A₁.action).IsStack (Scheme.fppfTopology.over S) := by
    dsimp only [J]
    erw [A₁.restrict]
    exact X₁.property.2
  have s₂ : (J.comp A₂.action).IsStack (Scheme.fppfTopology.over S) := by
    dsimp only [J]
    erw [A₂.restrict]
    exact X₂.property.2
  refine ⟨fun V => ?_, twoFibreProduct_isStack.{u, u + 1, u, u + 1} _ (J.whiskerLeft f) (J.whiskerLeft g)⟩
  have := h₁ V
  have := h₂ V
  exact TauCeti.Stack.twoFiberProduct.isGroupoid_obj.{u + 1, u, u, u + 1} (J.whiskerLeft f) (J.whiskerLeft g) ⟨V⟩

end HodgeAtoms.Stack
