module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w w' a b

attribute [local instance] CategoryTheory.uliftCategory

/-! ### Generic bicategorical helpers for strong transformations into `Cat` -/





/-! ### Abstract lifting of strong transformations along a fibrewise faithful transformation -/

section AbstractLift

variable {C : Type*} [Category* C]
  {K L₁ L₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b}}
  (π : L₁ ⟶ L₂) (α : K ⟶ L₂)


variable (SameBase : ∀ V : LocallyDiscrete Cᵒᵖ, L₁.obj V → L₁.obj V → Prop)
  (hSymm : ∀ V {a b : L₁.obj V}, SameBase V a b → SameBase V b a)
  (hFaithful : ∀ V {a b : L₁.obj V} {φ ψ : a ⟶ b},
    (π.app V).toFunctor.map φ = (π.app V).toFunctor.map ψ → φ = ψ)
  (hLiftHom : ∀ V {a b : L₁.obj V}, SameBase V a b →
    ∀ ψ : (π.app V).toFunctor.obj a ⟶ (π.app V).toFunctor.obj b,
      { φ : a ⟶ b // (π.app V).toFunctor.map φ = ψ })
  (objLift : ∀ V : LocallyDiscrete Cᵒᵖ, K.obj V → L₁.obj V)
  (objIso : ∀ V (x : K.obj V), (π.app V).toFunctor.obj (objLift V x) ≅ (α.app V).toFunctor.obj x)
  (hSameMap : ∀ V {x y : K.obj V}, (x ⟶ y) → SameBase V (objLift V x) (objLift V y))
  (hSameNat : ∀ {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V') (x : K.obj V),
    SameBase V' (objLift V' ((K.map f).toFunctor.obj x))
      ((L₁.map f).toFunctor.obj (objLift V x)))







end AbstractLift

/-! ### Slice-extension base change along `r : W ⟶ T` -/

/-- Extract the underlying scheme morphism `V ⟶ W` from an object of `(schemeStack W)(V)`. -/
def schemeStackObj {W : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (x : (schemeStack W).toSchPseudofunctor.obj V) : V.as.unop ⟶ W :=
  x.down.as


section SlicePullback




end SlicePullback

/-! ### Base change on the affine-line action domain -/


end HodgeAtoms.Stack
