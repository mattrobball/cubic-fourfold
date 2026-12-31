module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action

public noncomputable section

universe w v u v₁ u₁

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

section ScalarActionLaws

/-- Two-cells between parallel one-cells of a locally discrete bicategory are sent to
`eqToHom` by a pseudofunctor. -/
theorem scalarActionMap₂_eq_eqToHom {B₀ D : Type*} [Category B₀] [Bicategory D]
    (P : Pseudofunctor (LocallyDiscrete B₀) D) {a b : LocallyDiscrete B₀} {x y : a ⟶ b}
    (α : x ⟶ y) : P.map₂ α = eqToHom (congrArg P.map (LocallyDiscrete.eq_of_hom α)) := by
  obtain rfl := LocallyDiscrete.eq_of_hom α
  obtain rfl : α = 𝟙 x := Subsingleton.elim _ _
  simp

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}}

/-- The restriction functors of `P` satisfy the associativity law, componentwise. -/
theorem scalarActionRestr_assoc {c₀ c₁ c₂ c₃ : C} (u : c₃ ⟶ c₂) (v : c₂ ⟶ c₁) (w : c₁ ⟶ c₀)
    (x : P.obj ⟨op c₀⟩) :
    (P.mapComp (v ≫ w).op.toLoc u.op.toLoc).hom.toNatTrans.app x ≫
      (scalarActionRestr P u).map ((P.mapComp w.op.toLoc v.op.toLoc).hom.toNatTrans.app x) ≫
      (P.mapComp v.op.toLoc u.op.toLoc).inv.toNatTrans.app ((scalarActionRestr P w).obj x) ≫
      (P.mapComp w.op.toLoc (u ≫ v).op.toLoc).inv.toNatTrans.app x =
    eqToHom (congrArg (fun a => (scalarActionRestr P a).obj x) (Category.assoc u v w).symm) := by
  have h := P.map₂_associator_app w.op.toLoc v.op.toLoc u.op.toLoc x
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at h
  exact h.symm

/-- The restriction functors of `P` satisfy the left unit law, componentwise. -/
theorem scalarActionRestr_left_unit {c₀ c₁ : C} (w : c₁ ⟶ c₀) (x : P.obj ⟨op c₀⟩) :
    (P.mapComp (𝟙 c₀).op.toLoc w.op.toLoc).hom.toNatTrans.app x ≫
      (scalarActionRestr P w).map ((P.mapId ⟨op c₀⟩).hom.toNatTrans.app x) =
    eqToHom (congrArg (fun a => (scalarActionRestr P a).obj x) (Category.comp_id w)) := by
  have h := P.map₂_left_unitor_app w.op.toLoc x
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at h
  exact h.symm

/-- The restriction functors of `P` satisfy the right unit law, componentwise. -/
theorem scalarActionRestr_right_unit {c₀ c₁ : C} (w : c₁ ⟶ c₀) (x : P.obj ⟨op c₀⟩) :
    (P.mapComp w.op.toLoc (𝟙 c₁).op.toLoc).hom.toNatTrans.app x ≫
      (P.mapId ⟨op c₁⟩).hom.toNatTrans.app ((scalarActionRestr P w).obj x) =
    eqToHom (congrArg (fun a => (scalarActionRestr P a).obj x) (Category.id_comp w)) := by
  have h := P.map₂_right_unitor_app w.op.toLoc x
  rw [scalarActionMap₂_eq_eqToHom, Cat.eqToHom_app] at h
  exact h.symm

variable (D : ScalarAction O P)

/-- Inverse form of the mul restriction law, at the chosen products. -/
theorem ScalarAction.rho_mul_inv {c₀ c₁ : C} (f : c₁ ⟶ c₀) (s t : O.obj (op c₀))
    (x : P.obj ⟨op c₀⟩) :
    (D.scal c₁ (O.map f.op s)).map ((D.rho f t).inv.app x) ≫
      (D.rho f s).inv.app ((D.scal c₀ t).obj x) ≫
      (scalarActionRestr P f).map ((D.mul c₀ s t).inv.app x) =
    (D.mul c₁ (O.map f.op s) (O.map f.op t)).inv.app
        ((scalarActionRestr P f).obj x) ≫
      eqToHom (congrArg (fun a => (D.scal c₁ a).obj ((scalarActionRestr P f).obj x))
        (map_mul (O.map f.op).hom s t)).symm ≫
      (D.rho f (s * t)).inv.app x := by
  have h : (D.rho f (s * t)).app x ≪≫
      eqToIso (congrArg (fun a => (D.scal c₁ a).obj ((scalarActionRestr P f).obj x))
        (map_mul (O.map f.op).hom s t)) ≪≫
      (D.mul c₁ (O.map f.op s) (O.map f.op t)).app ((scalarActionRestr P f).obj x) =
    (scalarActionRestr P f).mapIso ((D.mul c₀ s t).app x) ≪≫
      (D.rho f s).app ((D.scal c₀ t).obj x) ≪≫
      (D.scal c₁ (O.map f.op s)).mapIso ((D.rho f t).app x) :=
    Iso.ext (D.rho_mul f s t x)
  simpa only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
    using (congrArg Iso.inv h).symm

/-- Inverse form of the restriction composition law. -/
theorem ScalarAction.rho_comp_inv {c₀ c₁ c₂ : C} (f : c₁ ⟶ c₀) (g : c₂ ⟶ c₁)
    (s : O.obj (op c₀)) (x : P.obj ⟨op c₀⟩) :
    (D.rho g (O.map f.op s)).inv.app ((scalarActionRestr P f).obj x) ≫
      (scalarActionRestr P g).map ((D.rho f s).inv.app x) ≫
      (P.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((D.scal c₀ s).obj x) =
    (D.scal c₂ (O.map g.op (O.map f.op s))).map
        ((P.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app x) ≫
      eqToHom (congrArg (fun a => (D.scal c₂ a).obj ((scalarActionRestr P (g ≫ f)).obj x))
        (O.map_comp_apply f.op g.op s)).symm ≫
      (D.rho (g ≫ f) s).inv.app x := by
  have h : (D.rho (g ≫ f) s).app x ≪≫
      eqToIso (congrArg (fun a => (D.scal c₂ a).obj ((scalarActionRestr P (g ≫ f)).obj x))
        (O.map_comp_apply f.op g.op s)) ≪≫
      (D.scal c₂ (O.map g.op (O.map f.op s))).mapIso
        ((Cat.Hom.toNatIso (P.mapComp f.op.toLoc g.op.toLoc)).app x) =
    (Cat.Hom.toNatIso (P.mapComp f.op.toLoc g.op.toLoc)).app ((D.scal c₀ s).obj x) ≪≫
      (scalarActionRestr P g).mapIso ((D.rho f s).app x) ≪≫
      (D.rho g (O.map f.op s)).app ((scalarActionRestr P f).obj x) :=
    Iso.ext (D.rho_comp f g s x)
  have h2 := (congrArg Iso.inv h).symm
  simp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc] at h2
  first | exact h2 | convert h2 using 1

/-- Inverse form of the restriction identity law. -/
theorem ScalarAction.rho_id_inv {c₀ : C} (s : O.obj (op c₀)) (x : P.obj ⟨op c₀⟩) :
    (P.mapId ⟨op c₀⟩).inv.toNatTrans.app ((D.scal c₀ s).obj x) =
    (D.scal c₀ s).map ((P.mapId ⟨op c₀⟩).inv.toNatTrans.app x) ≫
      eqToHom (congrArg (fun a => (D.scal c₀ a).obj ((scalarActionRestr P (𝟙 c₀)).obj x))
        (O.map_id_apply (op c₀) s)).symm ≫
      (D.rho (𝟙 c₀) s).inv.app x := by
  have h : (D.rho (𝟙 c₀) s).app x ≪≫
      eqToIso (congrArg (fun a => (D.scal c₀ a).obj ((scalarActionRestr P (𝟙 c₀)).obj x))
        (O.map_id_apply (op c₀) s)) ≪≫
      (D.scal c₀ s).mapIso ((Cat.Hom.toNatIso (P.mapId ⟨op c₀⟩)).app x) =
    (Cat.Hom.toNatIso (P.mapId ⟨op c₀⟩)).app ((D.scal c₀ s).obj x) :=
    Iso.ext (D.rho_id c₀ s x)
  have h2 := (congrArg Iso.inv h).symm
  simp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc] at h2
  first | exact h2 | convert h2 using 1

/-- Inverse form of the scalar ring associativity law. -/
theorem ScalarAction.mul_assoc_inv (c : C) (s t r : O.obj (op c)) (x : P.obj ⟨op c⟩) :
    (D.scal c s).map ((D.mul c t r).inv.app x) ≫
      (D.mul c s (t * r)).inv.app x ≫
      eqToHom (congrArg (fun a => (D.scal c a).obj x) (_root_.mul_assoc s t r)).symm =
    (D.mul c s t).inv.app ((D.scal c r).obj x) ≫ (D.mul c (s * t) r).inv.app x := by
  have h : (D.mul c (s * t) r).app x ≪≫ (D.mul c s t).app ((D.scal c r).obj x) =
    eqToIso (congrArg (fun a => (D.scal c a).obj x) (_root_.mul_assoc s t r)) ≪≫
      (D.mul c s (t * r)).app x ≪≫ (D.scal c s).mapIso ((D.mul c t r).app x) :=
    Iso.ext (D.mul_assoc c s t r x)
  simpa only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
    using (congrArg Iso.inv h).symm

/-- Inverse form of the restriction-at-one law. -/
theorem ScalarAction.rho_one_inv {c₀ c₁ : C} (f : c₁ ⟶ c₀) (x : P.obj ⟨op c₀⟩) :
    (scalarActionRestr P f).map ((D.one c₀).inv.app x) =
    (D.one c₁).inv.app ((scalarActionRestr P f).obj x) ≫
      eqToHom (congrArg (fun a => (D.scal c₁ a).obj ((scalarActionRestr P f).obj x))
        (map_one (O.map f.op).hom)).symm ≫
      (D.rho f 1).inv.app x := by
  have h : (D.rho f 1).app x ≪≫
      eqToIso (congrArg (fun a => (D.scal c₁ a).obj ((scalarActionRestr P f).obj x))
        (map_one (O.map f.op).hom)) ≪≫ (D.one c₁).app ((scalarActionRestr P f).obj x) =
    (scalarActionRestr P f).mapIso ((D.one c₀).app x) := Iso.ext (D.rho_one f x)
  simpa only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
    using (congrArg Iso.inv h).symm

/-- Inverse form of the scalar one-mul law. -/
theorem ScalarAction.one_mul_inv (c : C) (s : O.obj (op c)) (x : P.obj ⟨op c⟩) :
    eqToHom (congrArg (fun a => (D.scal c a).obj x) (_root_.one_mul s)).symm =
    (D.one c).inv.app ((D.scal c s).obj x) ≫ (D.mul c 1 s).inv.app x := by
  have h : (D.mul c 1 s).app x ≪≫ (D.one c).app ((D.scal c s).obj x) =
    eqToIso (congrArg (fun a => (D.scal c a).obj x) (_root_.one_mul s)) :=
    Iso.ext (D.one_mul c s x)
  simpa only [Iso.trans_inv, Iso.app_inv, eqToIso.inv, Category.assoc]
    using (congrArg Iso.inv h).symm

/-- Inverse form of the scalar mul-one law. -/
theorem ScalarAction.mul_one_inv (c : C) (s : O.obj (op c)) (x : P.obj ⟨op c⟩) :
    eqToHom (congrArg (fun a => (D.scal c a).obj x) (_root_.mul_one s)).symm =
    (D.scal c s).map ((D.one c).inv.app x) ≫ (D.mul c s 1).inv.app x := by
  have h : (D.mul c s 1).app x ≪≫ (D.scal c s).mapIso ((D.one c).app x) =
    eqToIso (congrArg (fun a => (D.scal c a).obj x) (_root_.mul_one s)) :=
    Iso.ext (D.mul_one c s x)
  simpa only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
    using (congrArg Iso.inv h).symm

end ScalarActionLaws

end HodgeAtoms.Stack
