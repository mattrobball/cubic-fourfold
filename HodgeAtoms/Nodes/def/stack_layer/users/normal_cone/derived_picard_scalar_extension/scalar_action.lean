module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.Algebra.Category.Ring.Basic

public noncomputable section

universe w v u v₁ u₁

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

section ScalarAction

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{w})
  (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁})

/-- The restriction functor of the pseudofunctor `P` along a morphism of `C`. -/
abbrev scalarActionRestr {c₀ c₁ : C} (f : c₁ ⟶ c₀) :
    P.obj ⟨op c₀⟩ ⥤ P.obj ⟨op c₁⟩ :=
  (P.map f.op.toLoc).toFunctor

/-- A scalar action of a ring presheaf `O` on the fibres of a category-valued pseudofunctor
`P` on `Cᵒᵖ`: for each section `s` an endofunctor of the fibre, with the unit and product
comparisons, compatible with the restriction functors of `P`. -/
structure ScalarAction where
  /-- The endofunctor of a fibre given by a scalar. -/
  scal : ∀ (c : C), O.obj (op c) → (P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩)
  /-- The product comparison. -/
  mul : ∀ (c : C) (s t : O.obj (op c)), scal c (s * t) ≅ scal c t ⋙ scal c s
  /-- The unit comparison. -/
  one : ∀ c : C, scal c 1 ≅ 𝟭 _
  /-- The comparison of restriction with the scalar action. -/
  rho : ∀ {c₀ c₁ : C} (f : c₁ ⟶ c₀) (s : O.obj (op c₀)),
    scal c₀ s ⋙ scalarActionRestr P f ≅
      scalarActionRestr P f ⋙ scal c₁ (O.map f.op s)
  mul_assoc : ∀ (c : C) (s t r : O.obj (op c)) (x : P.obj ⟨op c⟩),
    (mul c (s * t) r).hom.app x ≫ (mul c s t).hom.app ((scal c r).obj x) =
      eqToHom (congrArg (fun a => (scal c a).obj x) (_root_.mul_assoc s t r)) ≫
        (mul c s (t * r)).hom.app x ≫ (scal c s).map ((mul c t r).hom.app x)
  one_mul : ∀ (c : C) (s : O.obj (op c)) (x : P.obj ⟨op c⟩),
    (mul c 1 s).hom.app x ≫ (one c).hom.app ((scal c s).obj x) =
      eqToHom (congrArg (fun a => (scal c a).obj x) (_root_.one_mul s))
  mul_one : ∀ (c : C) (s : O.obj (op c)) (x : P.obj ⟨op c⟩),
    (mul c s 1).hom.app x ≫ (scal c s).map ((one c).hom.app x) =
      eqToHom (congrArg (fun a => (scal c a).obj x) (_root_.mul_one s))
  rho_mul : ∀ {c₀ c₁ : C} (f : c₁ ⟶ c₀) (s t : O.obj (op c₀)) (x : P.obj ⟨op c₀⟩),
    (rho f (s * t)).hom.app x ≫
        eqToHom (congrArg (fun a => (scal c₁ a).obj ((scalarActionRestr P f).obj x))
          (map_mul (O.map f.op).hom s t)) ≫
        (mul c₁ (O.map f.op s) (O.map f.op t)).hom.app ((scalarActionRestr P f).obj x) =
      (scalarActionRestr P f).map ((mul c₀ s t).hom.app x) ≫
        (rho f s).hom.app ((scal c₀ t).obj x) ≫
        (scal c₁ (O.map f.op s)).map ((rho f t).hom.app x)
  rho_one : ∀ {c₀ c₁ : C} (f : c₁ ⟶ c₀) (x : P.obj ⟨op c₀⟩),
    (rho f 1).hom.app x ≫
        eqToHom (congrArg (fun a => (scal c₁ a).obj ((scalarActionRestr P f).obj x))
          (map_one (O.map f.op).hom)) ≫
        (one c₁).hom.app ((scalarActionRestr P f).obj x) =
      (scalarActionRestr P f).map ((one c₀).hom.app x)
  rho_id : ∀ (c₀ : C) (s : O.obj (op c₀)) (x : P.obj ⟨op c₀⟩),
    (rho (𝟙 c₀) s).hom.app x ≫
        eqToHom (congrArg (fun a => (scal c₀ a).obj ((scalarActionRestr P (𝟙 c₀)).obj x))
          (O.map_id_apply (op c₀) s)) ≫
        (scal c₀ s).map ((P.mapId ⟨op c₀⟩).hom.toNatTrans.app x) =
      (P.mapId ⟨op c₀⟩).hom.toNatTrans.app ((scal c₀ s).obj x)
  rho_comp : ∀ {c₀ c₁ c₂ : C} (f : c₁ ⟶ c₀) (g : c₂ ⟶ c₁) (s : O.obj (op c₀))
      (x : P.obj ⟨op c₀⟩),
    (rho (g ≫ f) s).hom.app x ≫
        eqToHom (congrArg (fun a => (scal c₂ a).obj ((scalarActionRestr P (g ≫ f)).obj x))
          (O.map_comp_apply f.op g.op s)) ≫
        (scal c₂ (O.map g.op (O.map f.op s))).map
          ((P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) =
      (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((scal c₀ s).obj x) ≫
        (scalarActionRestr P g).map ((rho f s).hom.app x) ≫
        (rho g (O.map f.op s)).hom.app ((scalarActionRestr P f).obj x)

end ScalarAction

end HodgeAtoms.Stack
