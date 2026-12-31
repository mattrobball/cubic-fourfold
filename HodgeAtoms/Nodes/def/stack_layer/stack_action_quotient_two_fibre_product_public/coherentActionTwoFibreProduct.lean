module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u v w z r

namespace HodgeAtoms.Stack

local notation "Labels" G => Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "DoubleOp" G => Functor.toPseudofunctor (CategoryTheory.opOp (Labels G))
local notation "DoubleUnop" G => Functor.toPseudofunctor (CategoryTheory.unopUnop (Labels G))

/-- The pointwise 2-fibre product on the covariant category of group labels. -/
def coherentActionTwoFibreProduct {C : Type u} [Category.{v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F₀ F₁ F₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max z w}}
    {A₀ : CoherentGroupPresheafAction G F₀}
    {A₁ : CoherentGroupPresheafAction G F₁}
    {A₂ : CoherentGroupPresheafAction G F₂}
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    LocallyDiscrete (Labels G) ⥤ᵖ Cat.{w, max z w} :=
  (DoubleOp G).comp
    (TauCeti.Stack.twoFiberProduct.{z, w} ((DoubleUnop G).whiskerLeft f) ((DoubleUnop G).whiskerLeft g))


end HodgeAtoms.Stack
