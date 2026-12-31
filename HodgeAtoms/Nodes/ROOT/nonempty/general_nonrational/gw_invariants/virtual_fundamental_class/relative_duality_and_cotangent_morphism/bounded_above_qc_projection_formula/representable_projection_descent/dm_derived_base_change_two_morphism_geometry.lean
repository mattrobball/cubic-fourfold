module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

private lemma twoMorphism_unit_w {B : Type*} [Bicategory B] {X S T P V : B}
    {f : X ⟶ S} {g k : T ⟶ S} {a : g ≅ k}
    {p : P ⟶ X} {q : P ⟶ T} {pV : V ⟶ X} {qV : V ⟶ T}
    {isoFG : p ≫ f ≅ q ≫ g} {isoFK : pV ≫ f ≅ qV ≫ k}
    {hom : P ⟶ V} {inv : V ⟶ P}
    {w : hom ≫ pV ≅ p} {v : hom ≫ qV ≅ q}
    {inv_fst : inv ≫ p ≅ pV} {inv_snd : inv ≫ q ≅ qV}
    (h1 : hom ◁ isoFK.hom =
      (α_ hom pV f).inv ≫ w.hom ▷ f ≫ (isoFG.hom ≫ q ◁ a.hom) ≫ v.inv ▷ k ≫ (α_ hom qV k).hom)
    (h2 : inv ◁ isoFG.hom =
      (α_ inv p f).inv ≫ inv_fst.hom ▷ f ≫ (isoFK.hom ≫ qV ◁ a.inv) ≫
        inv_snd.inv ▷ g ≫ (α_ inv q g).hom) :
    let u₁ : 𝟙 P ≫ p ≅ (hom ≫ inv) ≫ p :=
      λ_ p ≪≫ w.symm ≪≫ Bicategory.whiskerLeftIso hom inv_fst.symm ≪≫ (α_ hom inv p).symm
    let u₂ : 𝟙 P ≫ q ≅ (hom ≫ inv) ≫ q :=
      λ_ q ≪≫ v.symm ≪≫ Bicategory.whiskerLeftIso hom inv_snd.symm ≪≫ (α_ hom inv q).symm
    u₁.hom ▷ f ≫ (α_ (hom ≫ inv) p f).hom ≫ (hom ≫ inv) ◁ isoFG.hom ≫ (α_ (hom ≫ inv) q g).inv =
      (α_ (𝟙 P) p f).hom ≫ (𝟙 P) ◁ isoFG.hom ≫ (α_ (𝟙 P) q g).inv ≫ u₂.hom ▷ g := by
  intro u₁ u₂
  have hcomp : (hom ≫ inv) ◁ isoFG.hom =
      (α_ hom inv (p ≫ f)).hom ≫ hom ◁ (inv ◁ isoFG.hom) ≫ (α_ hom inv (q ≫ g)).inv := by
    simp
  rw [hcomp, h2]
  simp only [u₁, u₂, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  have hc1 : (hom ◁ inv_fst.inv) ▷ f ≫ (α_ hom inv p).inv ▷ f ≫
      (α_ (hom ≫ inv) p f).hom ≫ (α_ hom inv (p ≫ f)).hom ≫
      hom ◁ (α_ inv p f).inv ≫ hom ◁ (inv_fst.hom ▷ f) = (α_ hom pV f).hom := by
    have hnat : hom ◁ (inv_fst.hom ▷ f) =
        (α_ hom (inv ≫ p) f).inv ≫ (hom ◁ inv_fst.hom) ▷ f ≫ (α_ hom pV f).hom := by
      bicategory
    rw [hnat]
    have hcoh : (α_ hom inv p).inv ▷ f ≫ (α_ (hom ≫ inv) p f).hom ≫
        (α_ hom inv (p ≫ f)).hom ≫ hom ◁ (α_ inv p f).inv ≫ (α_ hom (inv ≫ p) f).inv = 𝟙 _ := by
      bicategory
    rw [reassoc_of% hcoh, ← Bicategory.comp_whiskerRight_assoc,
      ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Bicategory.id_whiskerRight, Category.id_comp]
  rw [reassoc_of% hc1, h1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.inv_hom_whiskerRight_assoc]
  have hc_a : q ◁ a.hom ≫ v.inv ▷ k ≫ (α_ hom qV k).hom ≫ hom ◁ (qV ◁ a.inv) =
      v.inv ▷ g ≫ (α_ hom qV g).hom := by
    have h1' : (α_ hom qV k).hom ≫ hom ◁ (qV ◁ a.inv) =
        (hom ≫ qV) ◁ a.inv ≫ (α_ hom qV g).hom := by
      bicategory
    rw [h1']
    have h2' : v.inv ▷ k ≫ (hom ≫ qV) ◁ a.inv = q ◁ a.inv ≫ v.inv ▷ g := by
      simpa using (Bicategory.whisker_exchange v.inv a.inv).symm
    rw [reassoc_of% h2', ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.id_comp]
  rw [reassoc_of% hc_a]
  have hL : (Bicategory.leftUnitor p).hom ▷ f ≫ isoFG.hom =
      (α_ (𝟙 P) p f).hom ≫ (𝟙 P) ◁ isoFG.hom ≫ (α_ (𝟙 P) q g).inv ≫
        (Bicategory.leftUnitor q).hom ▷ g := by
    bicategory
  rw [reassoc_of% hL]
  have hR : hom ◁ (inv_snd.inv ▷ g) =
      (α_ hom qV g).inv ≫ (hom ◁ inv_snd.inv) ▷ g ≫ (α_ hom (inv ≫ q) g).hom := by
    bicategory
  rw [reassoc_of% hR]
  bicategory

private lemma twoMorphism_coherence_eq {B : Type*} [Bicategory B] {X S T P V : B}
    {f : X ⟶ S} {g k : T ⟶ S} {a : g ≅ k}
    {p : P ⟶ X} {q : P ⟶ T} {pV : V ⟶ X} {qV : V ⟶ T}
    {isoFG : p ≫ f ≅ q ≫ g} {isoFK : pV ≫ f ≅ qV ≫ k}
    {hom : P ⟶ V} {w : hom ≫ pV ≅ p} {v : hom ≫ qV ≅ q}
    (h1 : hom ◁ isoFK.hom =
      (α_ hom pV f).inv ≫ w.hom ▷ f ≫ (isoFG.hom ≫ q ◁ a.hom) ≫ v.inv ▷ k ≫ (α_ hom qV k).hom) :
    (Bicategory.associator hom pV f ≪≫
        Bicategory.whiskerLeftIso hom isoFK ≪≫
        (Bicategory.associator hom qV k).symm ≪≫
        Bicategory.whiskerRightIso v k ≪≫
        Bicategory.whiskerLeftIso q a.symm).hom =
      (Bicategory.whiskerRightIso w f ≪≫ isoFG).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  rw [h1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.inv_hom_whiskerRight_assoc,
    ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]

private lemma twoFiberProduct_twoMorphism_equiv.{v₁, u₁, v₂, w₂}
    {C : Type u₁} [Category.{v₁} C]
    {X S T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₂, max v₂ w₂}}
    (f : X ⟶ S) (g k : T ⟶ S) (a : g ≅ k) :
    let P := TauCeti.Stack.twoFiberProduct f g
    let V := TauCeti.Stack.twoFiberProduct f k
    let p : P ⟶ X := TauCeti.Stack.twoFiberProduct.fst f g
    let q : P ⟶ T := TauCeti.Stack.twoFiberProduct.snd f g
    let pV : V ⟶ X := TauCeti.Stack.twoFiberProduct.fst f k
    let qV : V ⟶ T := TauCeti.Stack.twoFiberProduct.snd f k
    ∃ (e : Bicategory.Equivalence P V)
      (v : e.hom ≫ qV ≅ q) (w : e.hom ≫ pV ≅ p),
      (Bicategory.associator e.hom pV f ≪≫
        Bicategory.whiskerLeftIso e.hom (TauCeti.Stack.twoFiberProduct.iso f k) ≪≫
        (Bicategory.associator e.hom qV k).symm ≪≫
        Bicategory.whiskerRightIso v k ≪≫
        Bicategory.whiskerLeftIso q a.symm).hom =
      (Bicategory.whiskerRightIso w f ≪≫ TauCeti.Stack.twoFiberProduct.iso f g).hom := by
  let P := TauCeti.Stack.twoFiberProduct f g
  let V := TauCeti.Stack.twoFiberProduct f k
  let p : P ⟶ X := TauCeti.Stack.twoFiberProduct.fst f g
  let q : P ⟶ T := TauCeti.Stack.twoFiberProduct.snd f g
  let pV : V ⟶ X := TauCeti.Stack.twoFiberProduct.fst f k
  let qV : V ⟶ T := TauCeti.Stack.twoFiberProduct.snd f k
  let e_hom : p ≫ f ≅ q ≫ k :=
    TauCeti.Stack.twoFiberProduct.iso f g ≪≫ Bicategory.whiskerLeftIso q a
  let hom : P ⟶ V := TauCeti.Stack.twoFiberProduct.lift f k p q e_hom
  let w : hom ≫ pV ≅ p := TauCeti.Stack.twoFiberProduct.liftCompFst f k p q e_hom
  let v : hom ≫ qV ≅ q := TauCeti.Stack.twoFiberProduct.liftCompSnd f k p q e_hom
  let e_inv : pV ≫ f ≅ qV ≫ g :=
    TauCeti.Stack.twoFiberProduct.iso f k ≪≫ Bicategory.whiskerLeftIso qV a.symm
  let inv : V ⟶ P := TauCeti.Stack.twoFiberProduct.lift f g pV qV e_inv
  let inv_fst : inv ≫ p ≅ pV := TauCeti.Stack.twoFiberProduct.liftCompFst f g pV qV e_inv
  let inv_snd : inv ≫ q ≅ qV := TauCeti.Stack.twoFiberProduct.liftCompSnd f g pV qV e_inv
  have h1 := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom f k p q e_hom
  have h2 := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom f g pV qV e_inv
  let u₁ : 𝟙 P ≫ p ≅ (hom ≫ inv) ≫ p :=
    Bicategory.leftUnitor p ≪≫ w.symm ≪≫ Bicategory.whiskerLeftIso hom inv_fst.symm ≪≫
      (α_ hom inv p).symm
  let u₂ : 𝟙 P ≫ q ≅ (hom ≫ inv) ≫ q :=
    Bicategory.leftUnitor q ≪≫ v.symm ≪≫ Bicategory.whiskerLeftIso hom inv_snd.symm ≪≫
      (α_ hom inv q).symm
  let unit : 𝟙 P ≅ hom ≫ inv :=
    TauCeti.Stack.twoFiberProduct.isoMk f g u₁ u₂ (twoMorphism_unit_w h1 h2)
  let c₁ : 𝟙 V ≫ pV ≅ (inv ≫ hom) ≫ pV :=
    Bicategory.leftUnitor pV ≪≫ inv_fst.symm ≪≫ Bicategory.whiskerLeftIso inv w.symm ≪≫
      (α_ inv hom pV).symm
  let c₂ : 𝟙 V ≫ qV ≅ (inv ≫ hom) ≫ qV :=
    Bicategory.leftUnitor qV ≪≫ inv_snd.symm ≪≫ Bicategory.whiskerLeftIso inv v.symm ≪≫
      (α_ inv hom qV).symm
  let counit : inv ≫ hom ≅ 𝟙 V :=
    (TauCeti.Stack.twoFiberProduct.isoMk f k c₁ c₂ (twoMorphism_unit_w h2 h1)).symm
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
  exact ⟨e, v, w, twoMorphism_coherence_eq h1⟩

/-- The geometric equivalence and its coherent projection comparisons for an
invertible change of the second map in a 2-fibre product. -/
@[blueprint "dm_derived_base_change_two_morphism_geometry"]
theorem dmDerivedBaseChangeTwoMorphismGeometry
    {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g k : StackInGroupoids.Hom T S)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor)) g k) :
    let P := twoFibreProductStack f g
    let V := twoFibreProductStack f k
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let pV : StackInGroupoids.Hom V X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
    let qV : StackInGroupoids.Hom V T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
    ∃ (e : Bicategory.Equivalence P.toSchPseudofunctor V.toSchPseudofunctor)
      (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := T.toSchPseudofunctor))
        (e.hom.vcomp qV) q)
      (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (e.hom.vcomp pV) p),
      (Bicategory.associator e.hom pV f ≪≫
        Bicategory.whiskerLeftIso e.hom (twoFibreProductComm.{u,u + 1} f k) ≪≫
        (Bicategory.associator e.hom qV k).symm ≪≫
        @Bicategory.whiskerRightIso (SchPseudofunctor.{u}) _
          P.toSchPseudofunctor T.toSchPseudofunctor S.toSchPseudofunctor
          (e.hom.vcomp qV) q v k ≪≫
        (@Bicategory.whiskerLeftIso (SchPseudofunctor.{u}) _
          P.toSchPseudofunctor T.toSchPseudofunctor S.toSchPseudofunctor q k g a.symm)).hom =
      (@Bicategory.whiskerRightIso (SchPseudofunctor.{u}) _
        P.toSchPseudofunctor X.toSchPseudofunctor S.toSchPseudofunctor
        (e.hom.vcomp pV) p w f ≪≫ twoFibreProductComm.{u,u + 1} f g).hom :=
  twoFiberProduct_twoMorphism_equiv.{u, u + 1, u, u + 1} f g k a

end HodgeAtoms.Stack
