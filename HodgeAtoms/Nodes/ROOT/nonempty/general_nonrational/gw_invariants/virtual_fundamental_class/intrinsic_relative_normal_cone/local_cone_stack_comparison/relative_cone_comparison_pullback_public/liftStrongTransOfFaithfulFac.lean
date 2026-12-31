module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.liftFunctorOfFaithful
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Thin
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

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






/-- The canonical invertible modification identifying `liftStrongTransOfFaithful ≫ π ≅ α`. -/
def liftStrongTransOfFaithfulFac :
    liftStrongTransOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
      hSameMap hSameNat ≫ π ≅ α :=
  Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents (objIso V) (fun {x y} u => by
      change (π.app V).toFunctor.map
          ((liftFunctorOfFaithful π α V (SameBase V) (hFaithful V) (hLiftHom V)
            (objLift V) (objIso V) (hSameMap V)).map u) ≫
        (objIso V y).hom = (objIso V x).hom ≫ (α.app V).toFunctor.map u
      rw [liftFunctorOfFaithful_map]
      dsimp only [liftFunctorOfFaithful, Functor.Faithful.div]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])))
    (fun {V V'} f => by
      apply Cat.Hom₂.ext
      ext x
      simp only [Cat.Hom₂.comp_app, Cat.Hom.isoMk_hom]
      rw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      change (objIso V' ((K.map f).toFunctor.obj x)).hom ≫ (α.naturality f).hom.toNatTrans.app x =
        ((π.app V').toFunctor.map
          (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
            hSameMap hSameNat f x).hom ≫
          (π.naturality f).hom.toNatTrans.app (objLift V x)) ≫
          (L₂.map f).toFunctor.map (objIso V x).hom
      rw [liftNatCompOfFaithful_map]
      dsimp only [liftFunctorOfFaithful, Functor.Faithful.div]
      have hInv := Cat.Hom.inv_hom_id_toNatTrans_app (π.naturality f) (objLift V x)
      simp only [Category.assoc]
      rw [← Category.assoc ((π.naturality f).inv.toNatTrans.app (objLift V x)), hInv,
        Category.id_comp, ← (L₂.map f).toFunctor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
      erw [Category.comp_id])

end AbstractLift

/-! ### Slice-extension base change along `r : W ⟶ T` -/



section SlicePullback




end SlicePullback

/-! ### Base change on the affine-line action domain -/


end HodgeAtoms.Stack
