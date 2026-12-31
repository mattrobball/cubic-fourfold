module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

local instance homCategoryStack (P Q : StackInGroupoids.{0}) :
    Category (Pseudofunctor.StrongTrans P.toSchPseudofunctor Q.toSchPseudofunctor) :=
  Pseudofunctor.StrongTrans.homCategory

/-- The functor between categorical pullbacks induced by an equivalence of the left factor and
an equivalence of the common target, with a comparison isomorphism over the target. -/
@[reducible]
def categoricalPullbackChange {A X K M V : Type*} [Category A] [Category X] [Category K]
    [Category M] [Category V] (πA : A ⥤ X) (πK : K ⥤ M) (g : X ⥤ M)
    (s : A ⥤ K) (θ : s ⋙ πK ≅ πA ⋙ g) (u : V ⥤ X) :
    CategoricalPullback πA u ⥤ CategoricalPullback πK (u ⋙ g) where
  obj x := ⟨s.obj x.fst, x.snd, θ.app x.fst ≪≫ g.mapIso x.iso⟩
  map {x y} f :=
    { fst := s.map f.fst
      snd := f.snd
      w := by
        have hnat := θ.hom.naturality f.fst
        change πK.map (s.map f.fst) ≫ (θ.hom.app y.fst ≫ g.map y.iso.hom) =
          (θ.hom.app x.fst ≫ g.map x.iso.hom) ≫ (u ⋙ g).map f.snd
        rw [← Category.assoc]
        have hnat' : πK.map (s.map f.fst) ≫ θ.hom.app y.fst =
            θ.hom.app x.fst ≫ g.map (πA.map f.fst) := hnat
        rw [hnat']
        rw [Category.assoc, Category.assoc]
        rw [← Functor.map_comp]
        rw [f.w]
        rw [CategoryTheory.Functor.map_comp]
        rfl }
  map_id x := by
    apply CategoricalPullback.hom_ext
    · exact s.map_id x.fst
    · rfl
  map_comp f g := by
    apply CategoricalPullback.hom_ext
    · exact s.map_comp f.fst g.fst
    · rfl

/-- Changing the common target along an equivalence and the left factor along an equivalence
induces an equivalence of the categorical pullbacks. -/
theorem isEquivalence_categoricalPullbackChange {A X K M V : Type*} [Category A] [Category X]
    [Category K] [Category M] [Category V] (πA : A ⥤ X) (πK : K ⥤ M) (g : X ⥤ M)
    [g.IsEquivalence] (s : A ⥤ K) [s.IsEquivalence] (θ : s ⋙ πK ≅ πA ⋙ g) (u : V ⥤ X) :
    (categoricalPullbackChange πA πK g s θ u).IsEquivalence := by
  let F := categoricalPullbackChange πA πK g s θ u
  have hFiso : ∀ x, (F.obj x).iso.hom = θ.hom.app x.fst ≫ g.map x.iso.hom := by
    intro x
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun {x y} f₁ f₂ h => ?_⟩
    apply CategoricalPullback.hom_ext
    · apply Functor.map_injective s
      have hfst := congrArg (fun m : (F.obj x) ⟶ (F.obj y) => m.fst) h
      simpa [F, categoricalPullbackChange] using hfst
    · have hsnd := congrArg (fun m : (F.obj x) ⟶ (F.obj y) => m.snd) h
      simpa [F, categoricalPullbackChange] using hsnd
  · refine ⟨fun {x y} k => ?_⟩
    let a₁ : x.fst ⟶ y.fst := Functor.preimage s k.fst
    have ha₁ : s.map a₁ = k.fst := Functor.map_preimage s k.fst
    have hkw : πK.map (s.map a₁) ≫ (θ.hom.app y.fst ≫ g.map y.iso.hom) =
        (θ.hom.app x.fst ≫ g.map x.iso.hom) ≫ g.map (u.map k.snd) := by
      have h := k.w
      rw [← ha₁] at h
      simpa [F, categoricalPullbackChange, hFiso x, hFiso y, Functor.comp_map,
        Category.assoc] using h
    have hnat := θ.hom.naturality a₁
    have hnat' : πK.map (s.map a₁) ≫ θ.hom.app y.fst =
        θ.hom.app x.fst ≫ g.map (πA.map a₁) := hnat
    have h1 : (θ.hom.app x.fst ≫ g.map (πA.map a₁)) ≫ g.map y.iso.hom =
        (θ.hom.app x.fst ≫ g.map x.iso.hom) ≫ g.map (u.map k.snd) := by
      have hk := hkw
      rw [← Category.assoc, hnat'] at hk
      exact hk
    rw [Category.assoc, Category.assoc] at h1
    have h2 : g.map (πA.map a₁) ≫ g.map y.iso.hom =
        g.map x.iso.hom ≫ g.map (u.map k.snd) :=
      (cancel_epi (θ.hom.app x.fst)).mp h1
    have hwg : g.map (πA.map a₁ ≫ y.iso.hom) =
        g.map (x.iso.hom ≫ u.map k.snd) := by
      simpa only [Functor.map_comp] using h2
    have hw : πA.map a₁ ≫ y.iso.hom = x.iso.hom ≫ u.map k.snd :=
      Functor.map_injective g hwg
    let f : x ⟶ y := ⟨a₁, k.snd, hw⟩
    refine ⟨f, ?_⟩
    apply CategoricalPullback.hom_ext
    · simpa [F, categoricalPullbackChange, f] using ha₁
    · simpa [F, categoricalPullbackChange, f]
  · refine ⟨fun y => ?_⟩
    let a₀ : A := s.objPreimage y.fst
    let j : s.obj a₀ ≅ y.fst := s.objObjPreimageIso y.fst
    let φ : g.obj (πA.obj a₀) ≅ g.obj (u.obj y.snd) :=
      (θ.app a₀).symm ≪≫ πK.mapIso j ≪≫ y.iso
    let e : πA.obj a₀ ≅ u.obj y.snd := g.preimageIso φ
    let x : CategoricalPullback πA u := ⟨a₀, y.snd, e⟩
    refine ⟨x, ⟨CategoricalPullback.mkIso j (Iso.refl y.snd) ?_⟩⟩
    have hmap_e : g.map e.hom = φ.hom := by
      simp [e]
    have hx : (F.obj x).iso.hom = θ.hom.app a₀ ≫ g.map e.hom := by
      simp [F, categoricalPullbackChange, x]
    have hφ : φ.hom = (θ.app a₀).inv ≫ πK.map j.hom ≫ y.iso.hom := by
      simp [φ]
    rw [hx, hmap_e, hφ, Iso.refl_hom, (u ⋙ g).map_id y.snd]
    have hcomp : (θ.hom.app a₀ ≫ (θ.app a₀).inv ≫ πK.map j.hom ≫ y.iso.hom) ≫
        𝟙 ((u ⋙ g).obj y.snd) =
        θ.hom.app a₀ ≫ (θ.app a₀).inv ≫ πK.map j.hom ≫ y.iso.hom :=
      Category.comp_id _
    rw [hcomp]
    change πK.map j.hom ≫ y.iso.hom =
      (θ.app a₀).hom ≫ ((θ.app a₀).inv ≫ πK.map j.hom ≫ y.iso.hom)
    rw [Iso.hom_inv_id_assoc]

/-- A fiberwise equivalence on the target and on the left factor of a 2-fibre product over a
stack `X` induces a fiberwise equivalence between `A ×_X V` and `K ×_M V`, where the second
morphism is the base change of the right leg along `g`. -/
theorem exists_fiberwiseEquiv_twoFibreProduct_changeBase {X M A K V : StackInGroupoids.{0}}
    (πA : StackInGroupoids.Hom A X) (πK : StackInGroupoids.Hom K M)
    (g : StackInGroupoids.Hom X M) (hg : g.IsFiberwiseEquiv)
    (s : StackInGroupoids.Hom A K) (hs : s.IsFiberwiseEquiv)
    (θ : s.vcomp πK ≅ πA.vcomp g) (u : StackInGroupoids.Hom V X) :
    ∃ L : StackInGroupoids.Hom (twoFibreProductStack πA u)
        (twoFibreProductStack πK (u.vcomp g)),
      L.IsFiberwiseEquiv ∧
        Nonempty (L.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} πK (u.vcomp g)) ≅
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} πA u) := by
  let Fst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} πA u
  let Snd := TauCeti.Stack.twoFiberProduct.snd.{1, 0} πA u
  let A' : StackInGroupoids.Hom (twoFibreProductStack πA u) K := Fst ≫ s
  let B' : StackInGroupoids.Hom (twoFibreProductStack πA u) V := Snd
  let θL : A' ≫ πK ≅ B' ≫ (u.vcomp g) :=
    (α_ Fst s πK) ≪≫
      Bicategory.whiskerLeftIso Fst θ ≪≫
      (α_ Fst πA g).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm πA u) g ≪≫
      (α_ Snd u g)
  let L : StackInGroupoids.Hom (twoFibreProductStack πA u)
      (twoFibreProductStack πK (u.vcomp g)) :=
    twoFibreProductLift πK (u.vcomp g) A' B' θL
  have hcomm : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct πA u).obj X),
      ((twoFibreProductComm πA u).hom.as.app X).toNatTrans.app k = k.iso.hom := by
    intro X k
    exact TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app πA u X k
  have hcomp_as : ∀ {P Q : StackInGroupoids.{0}}
      (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {α β γ : StackInGroupoids.Hom P Q} (Γ : α ⟶ β) (Δ : β ⟶ γ),
      (Γ ≫ Δ).as.app X = Γ.as.app X ≫ Δ.as.app X := by
    intro P Q X α β γ Γ Δ
    exact Pseudofunctor.StrongTrans.homCategory_comp_as_app Γ Δ X
  have hid_as : ∀ {P Q : StackInGroupoids.{0}}
      (X : LocallyDiscrete Scheme.{0}ᵒᵖ) {α : StackInGroupoids.Hom P Q},
      (𝟙 α : Pseudofunctor.StrongTrans.Hom α α).as.app X = 𝟙 (α.app X) := by
    intro P Q X α
    exact Pseudofunctor.StrongTrans.homCategory_id_as_app α X
  have hthetaL : ∀ (X : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : (TauCeti.Stack.twoFiberProduct πA u).obj X),
      (θL.hom.as.app X).toNatTrans.app k =
        (θ.hom.as.app X).toNatTrans.app k.fst ≫
          (g.app X).toFunctor.map k.iso.hom := by
    intro X k
    have hfst_app : ((TauCeti.Stack.twoFiberProduct.fst πA u).app X).toFunctor =
        CategoryTheory.Limits.CategoricalPullback.π₁
          (πA.app X).toFunctor (u.app X).toFunctor :=
      TauCeti.Stack.twoFiberProduct.fst_app_toFunctor πA u X
    have hsnd_app : ((TauCeti.Stack.twoFiberProduct.snd πA u).app X).toFunctor =
        CategoryTheory.Limits.CategoricalPullback.π₂
          (πA.app X).toFunctor (u.app X).toFunctor :=
      TauCeti.Stack.twoFiberProduct.snd_app_toFunctor πA u X
    have hfst_obj : ((TauCeti.Stack.twoFiberProduct.fst πA u).app X).toFunctor.obj k =
        k.fst :=
      (congrArg (fun F => F.obj k) hfst_app).trans
        (CategoryTheory.Limits.CategoricalPullback.π₁_obj
          (πA.app X).toFunctor (u.app X).toFunctor k)
    have hsnd_obj : ((TauCeti.Stack.twoFiberProduct.snd πA u).app X).toFunctor.obj k =
        k.snd :=
      (congrArg (fun F => F.obj k) hsnd_app).trans
        (CategoryTheory.Limits.CategoricalPullback.π₂_obj
          (πA.app X).toFunctor (u.app X).toFunctor k)
    simp only [θL, Fst, Snd, A', B', hcomm X k,
      hcomp_as (P := twoFibreProductStack πA u) (Q := M) X,
      Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom,
      CategoryTheory.Cat.Hom.toNatTrans_comp,
      NatTrans.comp_app,
      CategoryTheory.Cat.Hom.comp_toFunctor,
      CategoryTheory.Cat.Hom.comp_obj,
      CategoryTheory.Cat.Hom.comp_map,
      CategoryTheory.Functor.comp_obj,
      CategoryTheory.Cat.whiskerLeft_app,
      CategoryTheory.Cat.whiskerRight_app,
      CategoryTheory.Cat.associator_hom_app,
      CategoryTheory.Cat.associator_inv_app,
      hfst_obj, hsnd_obj,
      CategoryTheory.Limits.CategoricalPullback.π₁_obj,
      CategoryTheory.Limits.CategoricalPullback.π₂_obj,
      CategoryTheory.eqToHom_refl]
    change 𝟙 ((πK.app X).toFunctor.obj ((s.app X).toFunctor.obj k.fst)) ≫
        (θ.hom.as.app X).toNatTrans.app k.fst ≫
          𝟙 ((g.app X).toFunctor.obj ((πA.app X).toFunctor.obj k.fst)) ≫
            (g.app X).toFunctor.map k.iso.hom ≫
              𝟙 ((g.app X).toFunctor.obj ((u.app X).toFunctor.obj k.snd)) =
      (θ.hom.as.app X).toNatTrans.app k.fst ≫
        (g.app X).toFunctor.map k.iso.hom
    simp only [Category.id_comp, Category.comp_id]
    apply congrArg (fun m => (θ.hom.as.app X).toNatTrans.app k.fst ≫ m)
    exact Category.id_comp ((g.app X).toFunctor.map k.iso.hom)
  refine ⟨L, ?_, ?_⟩
  · rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    let X : LocallyDiscrete Scheme.{0}ᵒᵖ := .mk (op T)
    let sT := (s.app X).toFunctor
    let gT := (g.app X).toFunctor
    let uT := (u.app X).toFunctor
    let πAT := (πA.app X).toFunctor
    let πKT := (πK.app X).toFunctor
    have hsT : ∀ T, ((s.app (.mk (op T))).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff s).mp hs
    have hgT' : ∀ T, ((g.app (.mk (op T))).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff g).mp hg
    haveI : sT.IsEquivalence := hsT T
    haveI : gT.IsEquivalence := hgT' T
    change (L.app X).toFunctor.IsEquivalence
    let Lapp := TauCeti.Stack.twoFiberProduct.liftApp πK (u.vcomp g) A' B' θL X
    have hLapp_eq : (L.app X).toFunctor = Lapp :=
      TauCeti.Stack.twoFiberProduct.lift_app_toFunctor πK (u.vcomp g) A' B' θL X
    rw [hLapp_eq]
    have hLapp_obj_fst : ∀ x : (TauCeti.Stack.twoFiberProduct πA u).obj X,
        (Lapp.obj x).fst = sT.obj x.fst := by
      intro x
      simp [Lapp, A', Fst, sT, TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
        Pseudofunctor.StrongTrans.comp_app,
        CategoryTheory.Cat.Hom.comp_toFunctor,
        CategoryTheory.Cat.Hom.comp_obj,
        TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    have hLapp_obj_snd : ∀ x : (TauCeti.Stack.twoFiberProduct πA u).obj X,
        (Lapp.obj x).snd = x.snd := by
      intro x
      simp [Lapp, B', Snd, TauCeti.Stack.twoFiberProduct.liftApp_obj_snd,
        TauCeti.Stack.twoFiberProduct.snd_app_toFunctor]
    have hLapp_map_fst : ∀ {x y : (TauCeti.Stack.twoFiberProduct πA u).obj X}
        (f : x ⟶ y), (Lapp.map f).fst = sT.map f.fst := by
      intro x y f
      have hfst_app : ((TauCeti.Stack.twoFiberProduct.fst πA u).app X).toFunctor =
          CategoryTheory.Limits.CategoricalPullback.π₁
            (πA.app X).toFunctor (u.app X).toFunctor :=
        TauCeti.Stack.twoFiberProduct.fst_app_toFunctor πA u X
      simp [Lapp, A', Fst, sT, TauCeti.Stack.twoFiberProduct.liftApp_map_fst,
        Pseudofunctor.StrongTrans.comp_app,
        CategoryTheory.Cat.Hom.comp_toFunctor,
        CategoryTheory.Cat.Hom.comp_map]
      have hmapfst :
          (((TauCeti.Stack.twoFiberProduct.fst πA u).app X).toFunctor.map f) = f.fst := rfl
      exact congrArg (s.app X).toFunctor.map hmapfst
    have hLapp_map_snd : ∀ {x y : (TauCeti.Stack.twoFiberProduct πA u).obj X}
        (f : x ⟶ y), (Lapp.map f).snd = f.snd := by
      intro x y f
      simp [Lapp, B', Snd, TauCeti.Stack.twoFiberProduct.liftApp_map_snd]
      change (CategoryTheory.Limits.CategoricalPullback.π₂
        (πA.app X).toFunctor (u.app X).toFunctor).map f = f.snd
      rfl
    have hLapp_iso_hom : ∀ x : (TauCeti.Stack.twoFiberProduct πA u).obj X,
        (Lapp.obj x).iso.hom =
          (θ.hom.as.app X).toNatTrans.app x.fst ≫ gT.map x.iso.hom := by
      intro x
      have h1 := TauCeti.Stack.twoFiberProduct.liftApp_obj_iso πK (u.vcomp g) A' B' θL X x
      have h2 := TauCeti.Stack.twoFiberProduct.liftIso_hom πK (u.vcomp g) A' B' θL X x
      rw [show (Lapp.obj x).iso =
        TauCeti.Stack.twoFiberProduct.liftIso πK (u.vcomp g) A' B' θL X x from h1, h2]
      simpa [gT] using hthetaL X x
    let θX : (s.app X).toFunctor ⋙ (πK.app X).toFunctor ≅
        (πA.app X).toFunctor ⋙ (g.app X).toFunctor :=
      { hom := (θ.hom.as.app X).toNatTrans
        inv := (θ.inv.as.app X).toNatTrans
        hom_inv_id := by
          have h := congrArg
            (fun m : Pseudofunctor.StrongTrans.Hom (s.vcomp πK) (s.vcomp πK) =>
              (m.as.app X).toNatTrans) θ.hom_inv_id
          change @Eq (((Pseudofunctor.StrongTrans.vcomp s πK).app X).toFunctor ⟶
              ((Pseudofunctor.StrongTrans.vcomp s πK).app X).toFunctor)
            ((θ.hom.as.app X).toNatTrans ≫ (θ.inv.as.app X).toNatTrans)
            (𝟙 (((Pseudofunctor.StrongTrans.vcomp s πK).app X).toFunctor))
          simpa only [hcomp_as (P := A) (Q := M) X,
            hid_as (P := A) (Q := M) X,
            CategoryTheory.Cat.Hom.toNatTrans_comp,
            CategoryTheory.Cat.Hom.toNatTrans_id] using h
        inv_hom_id := by
          have h := congrArg
            (fun m : Pseudofunctor.StrongTrans.Hom (πA.vcomp g) (πA.vcomp g) =>
              (m.as.app X).toNatTrans) θ.inv_hom_id
          change @Eq (((Pseudofunctor.StrongTrans.vcomp πA g).app X).toFunctor ⟶
              ((Pseudofunctor.StrongTrans.vcomp πA g).app X).toFunctor)
            ((θ.inv.as.app X).toNatTrans ≫ (θ.hom.as.app X).toNatTrans)
            (𝟙 (((Pseudofunctor.StrongTrans.vcomp πA g).app X).toFunctor))
          simpa only [hcomp_as (P := A) (Q := M) X,
            hid_as (P := A) (Q := M) X,
            CategoryTheory.Cat.Hom.toNatTrans_comp,
            CategoryTheory.Cat.Hom.toNatTrans_id] using h }
    let F := categoricalPullbackChange πAT πKT gT sT θX uT
    have hF : F.IsEquivalence :=
      isEquivalence_categoricalPullbackChange πAT πKT gT sT θX uT
    have hF_iso_hom : ∀ x : (TauCeti.Stack.twoFiberProduct πA u).obj X,
        (F.obj x).iso.hom =
          (θ.hom.as.app X).toNatTrans.app x.fst ≫ gT.map x.iso.hom := by
      intro x
      simp [F, categoricalPullbackChange, θX]
    let e : Lapp ≅ F :=
      NatIso.ofComponents
        (fun x =>
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
              CategoryTheory.Functor.map_id]
            exact (hF_iso_hom x).trans (hLapp_iso_hom x).symm))
        (fun {x y} f => by
          apply CategoricalPullback.hom_ext
          · simp [F, categoricalPullbackChange, hLapp_map_fst, hLapp_map_snd]
          · simp [F, categoricalPullbackChange, hLapp_map_fst, hLapp_map_snd])
    exact (Functor.isEquivalence_iff_of_iso e).mpr hF
  · exact ⟨twoFibreProductLift_sndIso πK (u.vcomp g) A' B' θL⟩

end HodgeAtoms.Stack
