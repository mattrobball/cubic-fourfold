module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

/-! # Abstract canonical natural transformation on a 2-fibre product of pseudofunctors -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

private theorem coGrothendieck_map_vcomp_map {C : Type*} [Category* C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}} (α : F ⟶ G) (β : G ⟶ H)
    {x y : F.CoGrothendieck} (f : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map (α ≫ β)).map f =
      (Pseudofunctor.CoGrothendieck.map β).map ((Pseudofunctor.CoGrothendieck.map α).map f) := by
  have h := (Pseudofunctor.CoGrothendieck.mapCompIso α β).hom.naturality f
  change (Pseudofunctor.CoGrothendieck.map (α ≫ β)).map f ≫ eqToHom rfl =
    eqToHom rfl ≫ (Pseudofunctor.CoGrothendieck.map β).map
      ((Pseudofunctor.CoGrothendieck.map α).map f) at h
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

private theorem comp4_nat {D : Type*} [Category* D]
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c : D}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {f₃ : a₃ ⟶ b₃} {f₄ : a₄ ⟶ b₄}
    {p₁ : a₁ ⟶ a₂} {p₂ : a₂ ⟶ a₃} {p₃ : a₃ ⟶ a₄} {p₄ : a₄ ⟶ c}
    {q₁ : b₁ ⟶ b₂} {q₂ : b₂ ⟶ b₃} {q₃ : b₃ ⟶ b₄} {q₄ : b₄ ⟶ c}
    (h₁ : f₁ ≫ q₁ = p₁ ≫ f₂) (h₂ : f₂ ≫ q₂ = p₂ ≫ f₃)
    (h₃ : f₃ ≫ q₃ = p₃ ≫ f₄) (h₄ : f₄ ≫ q₄ = p₄) :
    f₁ ≫ q₁ ≫ q₂ ≫ q₃ ≫ q₄ = (p₁ ≫ p₂ ≫ p₃ ≫ p₄) ≫ 𝟙 c := by
  rw [Category.comp_id, ← Category.assoc, h₁, Category.assoc,
    ← Category.assoc f₂, h₂, Category.assoc, ← Category.assoc f₃, h₃, Category.assoc, h₄]

private theorem functor_map_comp_eq {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {a b c d : C} {f₁ : a ⟶ b} {f₂ : b ⟶ d} {g₁ : a ⟶ c} {g₂ : c ⟶ d}
    (h : f₁ ≫ f₂ = g₁ ≫ g₂) :
    G.map f₁ ≫ G.map f₂ = G.map g₁ ≫ G.map g₂ := by
  rw [← G.map_comp, ← G.map_comp, h]

private theorem twoFiberProduct_iso_naturality {C : Type*} [Category* C]
    {F G K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}} (p : F ⟶ K) (r : G ⟶ K)
    {x y : (TauCeti.Stack.twoFiberProduct.{1, 0} p r).CoGrothendieck} (f : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map p).map
        ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p r)).map f) ≫
      (Pseudofunctor.CoGrothendieck.ι K y.base).map y.fiber.iso.hom =
    (Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom ≫
      (Pseudofunctor.CoGrothendieck.map r).map
        ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p r)).map f) := by
  have h := (coGrothendieckMapIso (twoFibreProductComm.{0, 1} p r)).hom.naturality f
  rw [coGrothendieckMapIso_hom_app (twoFibreProductComm.{0, 1} p r) y,
    coGrothendieckMapIso_hom_app (twoFibreProductComm.{0, 1} p r) x,
    coGrothendieck_map_vcomp_map, coGrothendieck_map_vcomp_map] at h
  exact h

private theorem mixedCanonicalTorsorMapGen_naturality
    {C : Type*} [Category* C]
    {F' B' K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qL : F' ⟶ K) (cL : B' ⟶ K)
    {D₁ D₂ T_tot : Type*} [Category* D₁] [Category* D₂] [Category* T_tot]
    (σF : F'.CoGrothendieck ⥤ D₁) (σH : K.CoGrothendieck ⥤ D₂)
    (Mα : D₁ ⥤ D₂)
    (compQinv : σF ⋙ Mα ⟶ Pseudofunctor.CoGrothendieck.map qL ⋙ σH)
    (E_P : D₁ ⥤ T_tot) (U_tot : T_tot ⥤ D₂)
    (αinv : E_P ⋙ U_tot ⟶ Mα)
    (t : D₂)
    (toT : Pseudofunctor.CoGrothendieck.map cL ⋙ σH ⟶ (Functor.const _).obj t)
    {x y : (TauCeti.Stack.twoFiberProduct.{1, 0} qL cL).CoGrothendieck}
    (f : x ⟶ y) :
    let cFst := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL)
    let cSnd := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} qL cL)
    (E_P ⋙ U_tot).map (σF.map (cFst.map f)) ≫
      (αinv.app (σF.obj (cFst.obj y)) ≫
        compQinv.app (cFst.obj y) ≫
        σH.map ((Pseudofunctor.CoGrothendieck.ι K y.base).map y.fiber.iso.hom) ≫
        toT.app (cSnd.obj y)) =
    (αinv.app (σF.obj (cFst.obj x)) ≫
      compQinv.app (cFst.obj x) ≫
      σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom) ≫
      toT.app (cSnd.obj x)) ≫ 𝟙 t := by
  intro cFst cSnd
  have h1 := αinv.naturality (σF.map (cFst.map f))
  have h2 : Mα.map (σF.map (cFst.map f)) ≫ compQinv.app (cFst.obj y) =
      compQinv.app (cFst.obj x) ≫ σH.map ((Pseudofunctor.CoGrothendieck.map qL).map (cFst.map f)) :=
    compQinv.naturality (cFst.map f)
  have h3_raw := twoFiberProduct_iso_naturality qL cL f
  have h3 := functor_map_comp_eq σH h3_raw
  have h4 : σH.map ((Pseudofunctor.CoGrothendieck.map cL).map (cSnd.map f)) ≫ toT.app (cSnd.obj y) =
      toT.app (cSnd.obj x) :=
    (toT.naturality (cSnd.map f)).trans
      (Category.comp_id (f := (toT.app (cSnd.obj x) : _ ⟶ t)))
  exact comp4_nat h1 h2 h3 h4

/-- Abstract canonical natural transformation on the total category of a 2-fibre product of
pseudofunctors into a constant target object `t`. -/
def mixedCanonicalTorsorMapGen
    {C : Type*} [Category* C]
    {F' B' K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qL : F' ⟶ K) (cL : B' ⟶ K)
    {D₁ D₂ T_tot : Type*} [Category* D₁] [Category* D₂] [Category* T_tot]
    (σF : F'.CoGrothendieck ⥤ D₁) (σH : K.CoGrothendieck ⥤ D₂)
    (Mα : D₁ ⥤ D₂)
    (compQinv : σF ⋙ Mα ⟶ Pseudofunctor.CoGrothendieck.map qL ⋙ σH)
    (E_P : D₁ ⥤ T_tot) (U_tot : T_tot ⥤ D₂)
    (αinv : E_P ⋙ U_tot ⟶ Mα)
    (t : D₂)
    (toT : Pseudofunctor.CoGrothendieck.map cL ⋙ σH ⟶ (Functor.const _).obj t) :
    (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL) ⋙
      σF ⋙ E_P) ⋙ U_tot ⟶
    (Functor.const _).obj t :=
  let cFst := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL)
  let cSnd := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} qL cL)
  { app := fun x =>
      αinv.app (σF.obj (cFst.obj x)) ≫
        compQinv.app (cFst.obj x) ≫
        σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom) ≫
        toT.app (cSnd.obj x)
    naturality := fun {_ _} f =>
      mixedCanonicalTorsorMapGen_naturality qL cL σF σH Mα compQinv E_P U_tot αinv t toT f }

/-- Component formula for `mixedCanonicalTorsorMapGen`. -/
theorem mixedCanonicalTorsorMapGen_app
    {C : Type*} [Category* C]
    {F' B' K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qL : F' ⟶ K) (cL : B' ⟶ K)
    {D₁ D₂ T_tot : Type*} [Category* D₁] [Category* D₂] [Category* T_tot]
    (σF : F'.CoGrothendieck ⥤ D₁) (σH : K.CoGrothendieck ⥤ D₂)
    (Mα : D₁ ⥤ D₂)
    (compQinv : σF ⋙ Mα ⟶ Pseudofunctor.CoGrothendieck.map qL ⋙ σH)
    (E_P : D₁ ⥤ T_tot) (U_tot : T_tot ⥤ D₂)
    (αinv : E_P ⋙ U_tot ⟶ Mα)
    (t : D₂)
    (toT : Pseudofunctor.CoGrothendieck.map cL ⋙ σH ⟶ (Functor.const _).obj t)
    (x : (TauCeti.Stack.twoFiberProduct.{1, 0} qL cL).CoGrothendieck) :
    let cFst := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL)
    let cSnd := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} qL cL)
    (mixedCanonicalTorsorMapGen qL cL σF σH Mα compQinv E_P U_tot αinv t toT).app x =
      αinv.app (σF.obj (cFst.obj x)) ≫
        compQinv.app (cFst.obj x) ≫
        σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom) ≫
        toT.app (cSnd.obj x) := by
  rfl

end HodgeAtoms.Stack
