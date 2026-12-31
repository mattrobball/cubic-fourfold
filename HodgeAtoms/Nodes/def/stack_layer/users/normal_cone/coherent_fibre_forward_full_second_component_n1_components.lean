module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inverse of the canonical second-component comparison has the component given by the
second fiber-product structure isomorphism followed by the inverse outer fiber-product
structure isomorphism. -/
@[blueprint "coherent_fibre_forward_full_second_component_n1_components"]
theorem coherentFibreForwardFullSecondComponentN1Components
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Z Y)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) Z)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g) :
    let tX := t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let tZ := t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let pA := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a tX
    let pB := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} b tZ
    let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB
    let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB
    let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB
    let fstB := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} b tZ
    let PB := fstP ≫ pA
    let PV := sndP ≫ fstB
    let n1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅ PB ≫ tZ :=
      α_ PB t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
    let n2 : PB ≫ tZ ≅ sndP ≫ (pB ≫ tZ) :=
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} pA pB) tZ ≪≫
        α_ sndP pB tZ
    let n3 : sndP ≫ (pB ≫ tZ) ≅ sndP ≫ (fstB ≫ b) :=
      Bicategory.whiskerLeftIso sndP (twoFibreProductComm.{u, u + 1} b tZ).symm
    let n4 : sndP ≫ (fstB ≫ b) ≅ PV ≫ b := (α_ sndP fstB b).symm
    let N1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅ PV ≫ b :=
      n1 ≪≫ n2 ≪≫ n3 ≪≫ n4
    ∀ (S : Scheme.{u}ᵒᵖ) (x y : P.obj ⟨S⟩),
      ((N1.inv.as.app ⟨S⟩).toNatTrans.app x =
        x.snd.iso.hom ≫ (tZ.app ⟨S⟩).toFunctor.map x.iso.inv) ∧
      ((N1.inv.as.app ⟨S⟩).toNatTrans.app y =
        y.snd.iso.hom ≫ (tZ.app ⟨S⟩).toFunctor.map y.iso.inv) := by
  extract_lets tX tZ pA pB P fstP sndP fstB PB PV n1 n2 n3 n4 N1
  intro S x y
  have hcomp (z : P.obj ⟨S⟩) :
      (N1.inv.as.app ⟨S⟩).toNatTrans.app z =
        z.snd.iso.hom ≫ (tZ.app ⟨S⟩).toFunctor.map z.iso.inv := by
    have hn1 : (n1.inv.as.app ⟨S⟩).toNatTrans.app z = 𝟙 _ := by
      rfl
    have hn4 : (n4.inv.as.app ⟨S⟩).toNatTrans.app z = 𝟙 _ := by
      rfl
    have hn3 : (n3.inv.as.app ⟨S⟩).toNatTrans.app z =
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj z).iso.hom := by
      rfl
    have hn2 : (n2.inv.as.app ⟨S⟩).toNatTrans.app z =
        (tZ.app ⟨S⟩).toFunctor.map z.iso.inv := by
      change 𝟙 _ ≫ (tZ.app ⟨S⟩).toFunctor.map z.iso.inv = _
      simp only [Category.id_comp]
    simp only [N1, Iso.trans_inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app]
    rw [hn4, hn3, hn2, hn1]
    erw [Category.id_comp, Category.comp_id]
    rfl
  exact ⟨hcomp x, hcomp y⟩

end HodgeAtoms.Stack
