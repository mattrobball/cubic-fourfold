module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct.api
import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Lattice.Nat
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Biequivalence

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Labels" G => Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "LabelOp" G => Functor.toPseudofunctor (CategoryTheory.opOp (Labels G))
local notation "LabelUnop" G => Functor.toPseudofunctor (CategoryTheory.unopUnop (Labels G))

universe v w l

/-- The composite of a coherent equivariant map into the pointwise 2-fibre product of two coherent
equivariant maps with the first projection. -/
def coherentActionFibreProjection {C : Type u} [Category.{v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{l})
    {F₀ F₁ F₂ F₃ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
    {A₀ : CoherentGroupPresheafAction G F₀} {A₁ : CoherentGroupPresheafAction G F₁}
    {A₂ : CoherentGroupPresheafAction G F₂} {A₃ : CoherentGroupPresheafAction G F₃}
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (e : A₃.action ⟶ coherentActionTwoFibreProduct.{_, _, w, w + 1} G f g) :
    A₃.action ⟶ A₁.action :=
  (show A₃.action ⟶ (LabelOp G).comp (TauCeti.Stack.twoFiberProduct.{w + 1, w}
      ((LabelUnop G).whiskerLeft f) ((LabelUnop G).whiskerLeft g)) from e) ≫
    (LabelOp G).whiskerLeft (TauCeti.Stack.twoFiberProduct.fst.{w + 1, w}
      ((LabelUnop G).whiskerLeft f) ((LabelUnop G).whiskerLeft g)) ≫
    (show (LabelOp G).comp ((LabelUnop G).comp A₁.action) ⟶ A₁.action from
      ((CategoryTheory.Pseudofunctor.precompCompInv Cat.{w, w + 1}
          (CategoryTheory.opOp (Labels G)) (CategoryTheory.unopUnop (Labels G))).app
        A₁.action) ≫
        ((CategoryTheory.Pseudofunctor.precompIdHom Cat.{w, w + 1} (Labels G)).app
          A₁.action))

/-- The first projection on each fibre of the pointwise 2-fibre product assembles
to a coherent equivariant map, after precomposition with the given identification. -/
@[blueprint "coherent_action_fibre_projection"]
theorem coherentActionFibreProjection_exists {C : Type u} [Category.{v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{l})
    {F₀ F₁ F₂ F₃ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
    {A₀ : CoherentGroupPresheafAction G F₀} {A₁ : CoherentGroupPresheafAction G F₁}
    {A₂ : CoherentGroupPresheafAction G F₂} {A₃ : CoherentGroupPresheafAction G F₃}
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (e : A₃.action ⟶ coherentActionTwoFibreProduct.{_, _, w, w + 1} G f g) :
    ∃ p : A₃.action ⟶ A₁.action, ∀ x,
      (p.app x).toFunctor = (e.app x).toFunctor ⋙
        ((TauCeti.Stack.twoFiberProduct.fst.{w + 1, w}
          ((LabelUnop G).whiskerLeft f) ((LabelUnop G).whiskerLeft g)).app
          ((LabelOp G).obj x)).toFunctor :=
  ⟨coherentActionFibreProjection G f g e, fun _ => rfl⟩

end HodgeAtoms.Stack
