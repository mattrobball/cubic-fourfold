module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe v u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

/-- A functor between total categories over the base, given by its values on objects and
morphisms, comes from a map of pseudofunctors when the target has groupoid fibres. -/
theorem exists_strongTrans_of_total
    (F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}) [∀ S : C, IsGroupoid (G.obj ⟨op S⟩)]
    (obj : ∀ e : F.CoGrothendieck, G.obj ⟨op e.base⟩)
    (map : ∀ {e e' : F.CoGrothendieck} (k : e ⟶ e'),
      obj e ⟶ (G.map k.base.op.toLoc).toFunctor.obj (obj e'))
    (map_id : ∀ e : F.CoGrothendieck,
      (show (⟨e.base, obj e⟩ : G.CoGrothendieck) ⟶ ⟨e.base, obj e⟩ from
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (F := G)
          (X := ⟨e.base, obj e⟩) (Y := ⟨e.base, obj e⟩) (𝟙 e : e ⟶ e).base (map (𝟙 e))) = 𝟙 _)
    (map_comp : ∀ {e e' e'' : F.CoGrothendieck} (k : e ⟶ e') (l : e' ⟶ e''),
      (show (⟨e.base, obj e⟩ : G.CoGrothendieck) ⟶ ⟨e''.base, obj e''⟩ from
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (F := G)
          (X := ⟨e.base, obj e⟩) (Y := ⟨e''.base, obj e''⟩) (k ≫ l).base (map (k ≫ l))) =
      (show (⟨e.base, obj e⟩ : G.CoGrothendieck) ⟶ ⟨e'.base, obj e'⟩ from
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (F := G)
          (X := ⟨e.base, obj e⟩) (Y := ⟨e'.base, obj e'⟩) k.base (map k)) ≫
        (show (⟨e'.base, obj e'⟩ : G.CoGrothendieck) ⟶ ⟨e''.base, obj e''⟩ from
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (F := G)
          (X := ⟨e'.base, obj e'⟩) (Y := ⟨e''.base, obj e''⟩) l.base (map l))) :
    ∃ (α : F ⟶ G)
      (η : ∀ (S : C) (x : F.obj ⟨op S⟩), (α.app ⟨op S⟩).toFunctor.obj x ≅ obj ⟨S, x⟩),
      ∀ {e e' : F.CoGrothendieck} (k : e ⟶ e'),
        (CategoryTheory.Pseudofunctor.CoGrothendieck.map α).map k ≫
            (ι G e'.base).map (η e'.base e'.fiber).hom =
          (ι G e.base).map (η e.base e.fiber).hom ≫
            (show (⟨e.base, obj e⟩ : G.CoGrothendieck) ⟶ ⟨e'.base, obj e'⟩ from
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (F := G)
          (X := ⟨e.base, obj e⟩) (Y := ⟨e'.base, obj e'⟩) k.base (map k)) := by
  let H : F.CoGrothendieck ⥤ G.CoGrothendieck :=
    { obj := fun e => ⟨e.base, obj e⟩
      map := fun {e e'} k => (show (⟨e.base, obj e⟩ : G.CoGrothendieck) ⟶ ⟨e'.base, obj e'⟩ from
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (F := G)
          (X := ⟨e.base, obj e⟩) (Y := ⟨e'.base, obj e'⟩) k.base (map k))
      map_id := map_id
      map_comp := map_comp }
  let am : ∀ (S : C) (x y : F.obj ⟨op S⟩), (x ⟶ y) → (obj ⟨S, x⟩ ⟶ obj ⟨S, y⟩) :=
    fun S x y φ => map ((ι F S).map φ) ≫
      (G.mapId ⟨op S⟩).hom.toNatTrans.app (obj ⟨S, y⟩)
  have hfaith : ∀ (S : C) {a b : G.obj ⟨op S⟩} (f g : a ⟶ b),
      (ι G S).map f = (ι G S).map g → f = g := by
    intro S a b f g h
    have h' := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2
    have h'' := congrArg (· ≫ (G.mapId ⟨op S⟩).hom.toNatTrans.app b) h'
    simpa using h''
  have hcl : ∀ (K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}) {R S T : C} (f : R ⟶ S) (g : T ⟶ R)
      (z : K.obj ⟨op S⟩),
      cartesianLift ((K.map f.op.toLoc).toFunctor.obj z) g ≫ cartesianLift z f =
        (ι K T).map ((K.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app z) ≫
          cartesianLift z (g ≫ f) := by
    intro K R S T f g z
    refine Eq.trans ?_ (ι_map_comp_cartesianLift (G := K) (g ≫ f) _).symm
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · change 𝟙 _ ≫ (K.map g.op.toLoc).toFunctor.map (𝟙 _) ≫
          (K.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app z =
        (K.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app z ≫ 𝟙 _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have ham : ∀ (S : C) {x y : F.obj ⟨op S⟩} (φ : x ⟶ y),
      (ι G S).map (am S x y φ) = H.map ((ι F S).map φ) := by
    intro S x y φ
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · change (map ((ι F S).map φ) ≫ (G.mapId ⟨op S⟩).hom.toNatTrans.app (obj ⟨S, y⟩)) ≫
          (G.mapId ⟨op S⟩).inv.toNatTrans.app (obj ⟨S, y⟩) = map ((ι F S).map φ) ≫ 𝟙 _
      exact (Category.assoc _ _ _).trans (congrArg (fun t => map ((ι F S).map φ) ≫ t)
        (Cat.Hom.hom_inv_id_toNatTrans_app (G.mapId ⟨op S⟩) _))
  let app : ∀ a : LocallyDiscrete Cᵒᵖ, (F.obj a : Type u) ⥤ G.obj a := fun a =>
    { obj := fun x => obj ⟨a.as.unop, x⟩
      map := fun φ => am a.as.unop _ _ φ
      map_id := fun x => hfaith a.as.unop _ _ (by
        rw [ham, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (CategoryTheory.Functor.map_id (ι G a.as.unop) _).symm)
      map_comp := fun φ ψ => hfaith a.as.unop _ _ (by
        rw [CategoryTheory.Functor.map_comp, ham, ham, ham, CategoryTheory.Functor.map_comp]
        exact H.map_comp _ _) }
  have hι : ∀ (S : C) {x y : F.obj ⟨op S⟩} (φ : x ⟶ y),
      (ι G S).map ((app ⟨op S⟩).map φ) = H.map ((ι F S).map φ) := fun S _ _ φ => ham S φ
  let n : ∀ {R S : C} (f : R ⟶ S) (x : F.obj ⟨op S⟩),
      obj ⟨R, (F.map f.op.toLoc).toFunctor.obj x⟩ ⟶
        (G.map f.op.toLoc).toFunctor.obj (obj ⟨S, x⟩) :=
    fun f x => map (cartesianLift x f)
  have hlift : ∀ {R S : C} (f : R ⟶ S) (x : F.obj ⟨op S⟩),
      H.map (cartesianLift x f) =
        (ι G R).map (n f x) ≫ cartesianLift (obj ⟨S, x⟩) f := by
    intro R S f x
    exact (ι_map_comp_cartesianLift f _).symm
  have hinj : ∀ {R S : C} (f : R ⟶ S) {a : G.obj ⟨op R⟩} {b : G.obj ⟨op S⟩}
      (χ χ' : a ⟶ (G.map f.op.toLoc).toFunctor.obj b),
      (ι G R).map χ ≫ cartesianLift b f = (ι G R).map χ' ≫ cartesianLift b f → χ = χ' := by
    intro R S f a b χ χ' h
    rw [ι_map_comp_cartesianLift, ι_map_comp_cartesianLift] at h
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2
  have hnat : ∀ {R S : C} (f : R ⟶ S) {x y : F.obj ⟨op S⟩} (φ : x ⟶ y),
      am R ((F.map f.op.toLoc).toFunctor.obj x) ((F.map f.op.toLoc).toFunctor.obj y)
          ((F.map f.op.toLoc).toFunctor.map φ) ≫ n f y =
        n f x ≫ (G.map f.op.toLoc).toFunctor.map (am S x y φ) := by
    intro R S f x y φ
    apply hinj f
    have s1 : (ι G R).map (am R ((F.map f.op.toLoc).toFunctor.obj x) ((F.map f.op.toLoc).toFunctor.obj y)
          ((F.map f.op.toLoc).toFunctor.map φ) ≫ n f y) ≫
          cartesianLift (obj ⟨S, y⟩) f =
        (ι G R).map (am R ((F.map f.op.toLoc).toFunctor.obj x) ((F.map f.op.toLoc).toFunctor.obj y)
          ((F.map f.op.toLoc).toFunctor.map φ)) ≫
            (ι G R).map (n f y) ≫ cartesianLift (obj ⟨S, y⟩) f := by
          exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_comp _ _ _)).trans
            (Category.assoc _ _ _)
    have s2 : (ι G R).map (am R ((F.map f.op.toLoc).toFunctor.obj x) ((F.map f.op.toLoc).toFunctor.obj y)
          ((F.map f.op.toLoc).toFunctor.map φ)) ≫
            (ι G R).map (n f y) ≫ cartesianLift (obj ⟨S, y⟩) f =
        H.map ((ι F R).map ((F.map f.op.toLoc).toFunctor.map φ)) ≫
            H.map (cartesianLift y f) := by erw [ham, hlift]; rfl
    have s3 : H.map ((ι F R).map ((F.map f.op.toLoc).toFunctor.map φ)) ≫
            H.map (cartesianLift y f) =
        H.map ((ι F R).map ((F.map f.op.toLoc).toFunctor.map φ) ≫ cartesianLift y f) :=
          (H.map_comp _ _).symm
    have s4 : H.map ((ι F R).map ((F.map f.op.toLoc).toFunctor.map φ) ≫ cartesianLift y f) =
        H.map (cartesianLift x f ≫ (ι F S).map φ) :=
          congrArg H.map (cartesianLift_comp_ι_map (G := F) f φ).symm
    have s5 : H.map (cartesianLift x f ≫ (ι F S).map φ) =
        H.map (cartesianLift x f) ≫ H.map ((ι F S).map φ) := H.map_comp _ _
    have s6 : H.map (cartesianLift x f) ≫ H.map ((ι F S).map φ) =
        ((ι G R).map (n f x) ≫ cartesianLift (obj ⟨S, x⟩) f) ≫ (ι G S).map (am S x y φ) := by
          erw [ham, hlift]; rfl
    have s7 : ((ι G R).map (n f x) ≫ cartesianLift (obj ⟨S, x⟩) f) ≫ (ι G S).map (am S x y φ) =
        (ι G R).map (n f x) ≫ (ι G R).map ((G.map f.op.toLoc).toFunctor.map (am S x y φ)) ≫
            cartesianLift (obj ⟨S, y⟩) f := by
          exact (Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (cartesianLift_comp_ι_map (G := G) f _))
    have s8 : (ι G R).map (n f x) ≫ (ι G R).map ((G.map f.op.toLoc).toFunctor.map (am S x y φ)) ≫
            cartesianLift (obj ⟨S, y⟩) f =
        (ι G R).map (n f x ≫ (G.map f.op.toLoc).toFunctor.map (am S x y φ)) ≫
            cartesianLift (obj ⟨S, y⟩) f := by
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm)
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8)))))))
  let nat : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b),
      (F.map f).toFunctor ⋙ app b ≅ app a ⋙ (G.map f).toFunctor := fun {a b} f =>
    NatIso.ofComponents (fun x =>
        @asIso (G.obj ⟨op b.as.unop⟩) _ _ _ (n f.as.unop x) (IsGroupoid.all_isIso _))
      (fun φ => hnat f.as.unop φ)
  have hid : ∀ (K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}) (S : C) (z : K.obj ⟨op S⟩),
      cartesianLift z (𝟙 S) = (ι K S).map ((K.mapId ⟨op S⟩).hom.toNatTrans.app z) := by
    intro K S z
    fapply Pseudofunctor.CoGrothendieck.Hom.ext
    · rfl
    · change 𝟙 _ = ((K.mapId ⟨op S⟩).hom.toNatTrans.app z ≫
        (K.mapId ⟨op S⟩).inv.toNatTrans.app z) ≫ 𝟙 _
      rw [Category.comp_id, Cat.Hom.hom_inv_id_toNatTrans_app]
  have nat_id : ∀ (a : LocallyDiscrete Cᵒᵖ) (X : F.obj a),
      (nat (𝟙 a)).hom.app X ≫ (G.mapId a).hom.toNatTrans.app ((app a).obj X) =
        (app a).map ((F.mapId a).hom.toNatTrans.app X) := by
    intro a X
    refine hfaith a.as.unop
      (n (𝟙 a.as.unop) X ≫ (G.mapId a).hom.toNatTrans.app (obj ⟨a.as.unop, X⟩))
      (am a.as.unop _ _ ((F.mapId a).hom.toNatTrans.app X)) ?_
    have s1 : (ι G a.as.unop).map
          (n (𝟙 a.as.unop) X ≫ (G.mapId a).hom.toNatTrans.app (obj ⟨a.as.unop, X⟩)) =
        (ι G a.as.unop).map (n (𝟙 a.as.unop) X) ≫
            cartesianLift (obj ⟨a.as.unop, X⟩) (𝟙 a.as.unop) := by
          exact (CategoryTheory.Functor.map_comp _ _ _).trans
            (congrArg (_ ≫ ·) (hid G _ _).symm)
    have s2 : (ι G a.as.unop).map (n (𝟙 a.as.unop) X) ≫
            cartesianLift (obj ⟨a.as.unop, X⟩) (𝟙 a.as.unop) =
        H.map (cartesianLift X (𝟙 a.as.unop)) := (hlift _ _).symm
    have s3 : H.map (cartesianLift X (𝟙 a.as.unop)) =
        H.map ((ι F a.as.unop).map ((F.mapId a).hom.toNatTrans.app X)) :=
          congrArg H.map (hid F _ X)
    have s4 : H.map ((ι F a.as.unop).map ((F.mapId a).hom.toNatTrans.app X)) =
        (ι G a.as.unop).map (am a.as.unop _ _ ((F.mapId a).hom.toNatTrans.app X)) :=
          (ham _ _).symm
    exact s1.trans (s2.trans (s3.trans (s4)))
  have nat_comp : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (X : F.obj a),
      (nat (f ≫ g)).hom.app X ≫ (G.mapComp f g).hom.toNatTrans.app ((app a).obj X) =
        (app c).map ((F.mapComp f g).hom.toNatTrans.app X) ≫
          (nat g).hom.app ((F.map f).toFunctor.obj X) ≫
            (G.map g).toFunctor.map ((nat f).hom.app X) := by
    intro a b c f g X
    have key : ∀ {R S T : C} (f : R ⟶ S) (g : T ⟶ R) (x : F.obj ⟨op S⟩),
        n (g ≫ f) x ≫ (G.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app (obj ⟨S, x⟩) =
          am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
            n g ((F.map f.op.toLoc).toFunctor.obj x) ≫
              (G.map g.op.toLoc).toFunctor.map (n f x) := by
      intro R S T f g x
      have hF : cartesianLift x (g ≫ f) =
          (ι F T).map ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
            cartesianLift ((F.map f.op.toLoc).toFunctor.obj x) g ≫ cartesianLift x f := by
        refine Eq.symm ((congrArg (fun t => (ι F T).map
          ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫ t)
          (hcl F f g x)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ cartesianLift x (g ≫ f))
            ((CategoryTheory.Functor.map_comp (ι F T) _ _).symm.trans
              ((congrArg (ι F T).map (Cat.Hom.hom_inv_id_toNatTrans_app
                (F.mapComp f.op.toLoc g.op.toLoc) x)).trans
                (CategoryTheory.Functor.map_id _ _)))).trans (Category.id_comp _))))
      have hmain : n (g ≫ f) x =
          (am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
            n g ((F.map f.op.toLoc).toFunctor.obj x) ≫
              (G.map g.op.toLoc).toFunctor.map (n f x)) ≫
            (G.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app (obj ⟨S, x⟩) := by
        have gen : ∀ {x1 x2 x3 x4 x5 : G.obj ⟨op T⟩} {w : G.CoGrothendieck}
            (a : x1 ⟶ x2) (b : x2 ⟶ x3) (c : x3 ⟶ x4) (d : x4 ⟶ x5)
            (z : (ι G T).obj x5 ⟶ w),
            (ι G T).map a ≫ (ι G T).map b ≫ (ι G T).map c ≫ (ι G T).map d ≫ z =
              (ι G T).map ((a ≫ b ≫ c) ≫ d) ≫ z := by
          intro x1 x2 x3 x4 x5 w a b c d z
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        apply hinj (g ≫ f)
        have s1 : (ι G T).map (n (g ≫ f) x) ≫ cartesianLift (obj ⟨S, x⟩) (g ≫ f) =
            H.map (cartesianLift x (g ≫ f)) := (hlift _ _).symm
        have s2 : H.map (cartesianLift x (g ≫ f)) =
            H.map ((ι F T).map ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                H.map (cartesianLift ((F.map f.op.toLoc).toFunctor.obj x) g) ≫
                  H.map (cartesianLift x f) :=
              (congrArg H.map hF).trans ((H.map_comp _ _).trans
                (congrArg _ (H.map_comp _ _)))
        have s3 : H.map ((ι F T).map ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                H.map (cartesianLift ((F.map f.op.toLoc).toFunctor.obj x) g) ≫
                  H.map (cartesianLift x f) =
            (ι G T).map (am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                ((ι G T).map (n g ((F.map f.op.toLoc).toFunctor.obj x)) ≫
                  cartesianLift (obj ⟨R, (F.map f.op.toLoc).toFunctor.obj x⟩) g) ≫
                  ((ι G R).map (n f x) ≫ cartesianLift (obj ⟨S, x⟩) f) := by
              erw [ham, hlift, hlift]; rfl
        have s4 : (ι G T).map (am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                ((ι G T).map (n g ((F.map f.op.toLoc).toFunctor.obj x)) ≫
                  cartesianLift (obj ⟨R, (F.map f.op.toLoc).toFunctor.obj x⟩) g) ≫
                  ((ι G R).map (n f x) ≫ cartesianLift (obj ⟨S, x⟩) f) =
            (ι G T).map (am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                (ι G T).map (n g ((F.map f.op.toLoc).toFunctor.obj x)) ≫
                  (ι G T).map ((G.map g.op.toLoc).toFunctor.map (n f x)) ≫
                    (cartesianLift ((G.map f.op.toLoc).toFunctor.obj (obj ⟨S, x⟩)) g ≫
                      cartesianLift (obj ⟨S, x⟩) f) := by
              exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) (cartesianLift_comp_ι_map (G := G) g _)).trans
                    (Category.assoc _ _ _)))))
        have s5 : (ι G T).map (am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                (ι G T).map (n g ((F.map f.op.toLoc).toFunctor.obj x)) ≫
                  (ι G T).map ((G.map g.op.toLoc).toFunctor.map (n f x)) ≫
                    (cartesianLift ((G.map f.op.toLoc).toFunctor.obj (obj ⟨S, x⟩)) g ≫
                      cartesianLift (obj ⟨S, x⟩) f) =
            (ι G T).map (am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                (ι G T).map (n g ((F.map f.op.toLoc).toFunctor.obj x)) ≫
                  (ι G T).map ((G.map g.op.toLoc).toFunctor.map (n f x)) ≫
                    (ι G T).map ((G.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app
                      (obj ⟨S, x⟩)) ≫ cartesianLift (obj ⟨S, x⟩) (g ≫ f) := by
              exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (hcl G f g _)))
        have s6 : (ι G T).map (am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
                (ι G T).map (n g ((F.map f.op.toLoc).toFunctor.obj x)) ≫
                  (ι G T).map ((G.map g.op.toLoc).toFunctor.map (n f x)) ≫
                    (ι G T).map ((G.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app
                      (obj ⟨S, x⟩)) ≫ cartesianLift (obj ⟨S, x⟩) (g ≫ f) =
            (ι G T).map ((am T ((F.map (g ≫ f).op.toLoc).toFunctor.obj x)
              ((F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
              ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
                n g ((F.map f.op.toLoc).toFunctor.obj x) ≫
                  (G.map g.op.toLoc).toFunctor.map (n f x)) ≫
                (G.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app (obj ⟨S, x⟩)) ≫
                cartesianLift (obj ⟨S, x⟩) (g ≫ f) := by
              exact gen _ _ _ _ _
        exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6)))))
      exact (congrArg (· ≫ (G.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app _) hmain).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (Cat.Hom.inv_hom_id_toNatTrans_app (G.mapComp f.op.toLoc g.op.toLoc) _)).trans
          (Category.comp_id _)))
    exact key f.as.unop g.as.unop X
  let α : F ⟶ G :=
    Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete F G app
      (fun f => nat f) nat_id nat_comp
  refine ⟨α, fun S x => Iso.refl _, fun {e e'} k => ?_⟩
  have e1 : (ι F e.base).map k.fiber ≫ cartesianLift e'.fiber k.base = k :=
    ι_map_comp_cartesianLift k.base k.fiber
  have hk : (CategoryTheory.Pseudofunctor.CoGrothendieck.map α).map k = H.map k := by
    have s1 : (CategoryTheory.Pseudofunctor.CoGrothendieck.map α).map k =
        (ι G e.base).map (am e.base e.fiber ((F.map k.base.op.toLoc).toFunctor.obj e'.fiber) k.fiber ≫ n k.base e'.fiber) ≫
            cartesianLift (obj ⟨e'.base, e'.fiber⟩) k.base :=
          (ι_map_comp_cartesianLift (G := G) k.base _).symm
    have s2 : (ι G e.base).map (am e.base e.fiber ((F.map k.base.op.toLoc).toFunctor.obj e'.fiber) k.fiber ≫ n k.base e'.fiber) ≫
            cartesianLift (obj ⟨e'.base, e'.fiber⟩) k.base =
        (ι G e.base).map (am e.base e.fiber ((F.map k.base.op.toLoc).toFunctor.obj e'.fiber) k.fiber) ≫
            (ι G e.base).map (n k.base e'.fiber) ≫
              cartesianLift (obj ⟨e'.base, e'.fiber⟩) k.base := by
          exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_comp _ _ _)).trans
            (Category.assoc _ _ _)
    have s3 : (ι G e.base).map (am e.base e.fiber ((F.map k.base.op.toLoc).toFunctor.obj e'.fiber) k.fiber) ≫
            (ι G e.base).map (n k.base e'.fiber) ≫
              cartesianLift (obj ⟨e'.base, e'.fiber⟩) k.base =
        H.map ((ι F e.base).map k.fiber) ≫ H.map (cartesianLift e'.fiber k.base) := by
          erw [ham, hlift]; rfl
    have s4 : H.map ((ι F e.base).map k.fiber) ≫ H.map (cartesianLift e'.fiber k.base) =
        H.map ((ι F e.base).map k.fiber ≫ cartesianLift e'.fiber k.base) :=
          (H.map_comp _ _).symm
    have s5 : H.map ((ι F e.base).map k.fiber ≫ cartesianLift e'.fiber k.base) =
        H.map k := congrArg H.map e1
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5))))
  rw [hk, Iso.refl_hom, Iso.refl_hom]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

end HodgeAtoms.Stack
