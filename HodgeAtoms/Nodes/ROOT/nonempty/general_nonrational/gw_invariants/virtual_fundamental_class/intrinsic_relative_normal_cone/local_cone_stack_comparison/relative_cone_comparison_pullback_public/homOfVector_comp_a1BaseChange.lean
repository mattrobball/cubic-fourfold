module

public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicGeometry.Stack.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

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



section SlicePullback

variable {C : Type u} [Category.{v} C] {T W : C}
  (r : W ⟶ T) (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{w, w'})
  (hLoc : ∀ U, LocallySmall.{v} (F.obj U))
  {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max u v w'}}
  (α : letI : ∀ U, LocallySmall.{v} (F.obj U) := hLoc
      K ⟶ sliceExtension (Pseudofunctor.shrinkHoms F :
        LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{v, w'}))
  (hK : K ⟶ Pseudofunctor.ofPresheaf.{max u v w'} (yoneda.obj W))
  (hBase : ∀ (V : LocallyDiscrete Cᵒᵖ) (x : K.obj V),
      letI : ∀ U, LocallySmall.{v} (F.obj U) := hLoc
      SliceExtension.g (show (totalProj (Pseudofunctor.shrinkHoms F :
            LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{v, w'})).Fiber V.as.unop from
          (α.app V).toFunctor.obj x) =
        ((hK.app V).toFunctor.obj x).down.as ≫ r)



end SlicePullback

/-! ### Base change on the affine-line action domain -/

@[simp]
lemma homOfVector_comp_a1BaseChange {T W V : Scheme.{0}} (r : W ⟶ T)
    (g : V ⟶ W) (s : Γ(V, ⊤)) :
    AffineSpace.homOfVector g (fun _ : PUnit.{1} => s) ≫ AffineSpace.map PUnit.{1} r =
      AffineSpace.homOfVector (g ≫ r) (fun _ : PUnit.{1} => s) := by
  dsimp [AffineSpace.map]
  rw [AffineSpace.comp_homOfVector]
  congr 1
  · rw [← Category.assoc, AffineSpace.homOfVector_over]
  · funext i
    exact AffineSpace.homOfVector_appTop_coord g (fun _ : PUnit.{1} => s) i

end HodgeAtoms.Stack
