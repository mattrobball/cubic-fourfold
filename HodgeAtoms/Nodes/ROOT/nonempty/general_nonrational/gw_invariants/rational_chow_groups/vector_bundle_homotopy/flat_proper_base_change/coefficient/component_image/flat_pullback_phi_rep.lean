module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem flatPullbackPhiRep_fiberEquiv
    {F G H I : SchPseudofunctor.{u}}
    (f : F ⟶ G) (incl : H ⟶ G) (t : I ⟶ H)
    (φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ incl) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl)
    (α : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (t ≫ incl))
    (β : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)) ≫ t)
    (hComp : α.hom ▷ f ≫ (twoFibreProductComm.{u, u + 1} f (t ≫ incl)).hom ≫
      (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)) t incl).inv =
      (α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl) f).hom ≫
        φ ◁ (twoFibreProductComm.{u, u + 1} f incl).hom ≫
        (α_ φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) incl).inv ≫ β.hom ▷ incl)
    {P : SchPseudofunctor.{u}}
    (s : P.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl)) :
    ∃ e : Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} t
          (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl))
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} φ s),
      ∀ (b : Scheme.{u}ᵒᵖ)
        (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} t
          (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)).obj ⟨b⟩),
        ((e.hom.app ⟨b⟩).toFunctor.obj x).snd = x.snd := by
  let L := TauCeti.Stack.twoFiberProduct.{u + 1, u} t
    (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)
  let R := TauCeti.Stack.twoFiberProduct.{u + 1, u} φ s
  let πI : L ⟶ I := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t
    (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)
  let πP : L ⟶ P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t
    (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)
  let a₁ : L ⟶ F := (πP ≫ s) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl
  let ea : a₁ ≫ f ≅ πI ≫ (t ≫ incl) :=
    (α_ (πP ≫ s) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl) f) ≪≫
    Bicategory.whiskerLeftIso (πP ≫ s) (TauCeti.Stack.twoFiberProduct.iso f incl) ≪≫
    (α_ (πP ≫ s) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) incl).symm ≪≫
    Bicategory.whiskerRightIso
      ((α_ πP s (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)) ≪≫
        (TauCeti.Stack.twoFiberProduct.iso t
          (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)).symm) incl ≪≫
    (α_ πI t incl)
  let a : L ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ incl) :=
    TauCeti.Stack.twoFiberProduct.lift f (t ≫ incl) a₁ πI ea
  let e₁ : (a ≫ φ) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl ≅
      (πP ≫ s) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl :=
    (α_ a φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl)) ≪≫
    Bicategory.whiskerLeftIso a α ≪≫
    TauCeti.Stack.twoFiberProduct.liftCompFst f (t ≫ incl) a₁ πI ea
  let e₂ : (a ≫ φ) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl ≅
      (πP ≫ s) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl :=
    (α_ a φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)) ≪≫
    Bicategory.whiskerLeftIso a β ≪≫
    (α_ a (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)) t).symm ≪≫
    Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd f (t ≫ incl) a₁ πI ea) t ≪≫
    TauCeti.Stack.twoFiberProduct.iso t
      (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) ≪≫
    (α_ πP s (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)).symm
  have hCompApp : ∀ (X : Scheme.{u}ᵒᵖ)
      (z : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} f (t ≫ incl) X),
      (f.app ⟨X⟩).toFunctor.map ((α.hom.as.app ⟨X⟩).toNatTrans.app z) ≫ z.iso.hom =
        ((φ.app ⟨X⟩).toFunctor.obj z).iso.hom ≫
          (incl.app ⟨X⟩).toFunctor.map ((β.hom.as.app ⟨X⟩).toNatTrans.app z) := by
    intro X z
    have h := congrArg (fun m => (m.as.app ⟨X⟩).toNatTrans.app z) hComp
    change (f.app ⟨X⟩).toFunctor.map ((α.hom.as.app ⟨X⟩).toNatTrans.app z) ≫ z.iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ ((φ.app ⟨X⟩).toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫
        (incl.app ⟨X⟩).toFunctor.map ((β.hom.as.app ⟨X⟩).toNatTrans.app z) at h
    erw [Category.comp_id, Category.id_comp, Category.id_comp] at h
    exact h
  let eHom : a ≫ φ ≅ πP ≫ s :=
    TauCeti.Stack.twoFiberProduct.isoMk f incl e₁ e₂ (by
      ext ⟨X⟩ x
      let x' : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} t
          (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) X := x
      let z : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} f (t ≫ incl) X := (a.app ⟨X⟩).toFunctor.obj x'
      have hz := hCompApp X z
      have hziso : z.iso.hom =
          ((s.app ⟨X⟩).toFunctor.obj x'.snd).iso.hom ≫
            (incl.app ⟨X⟩).toFunctor.map x'.iso.inv := by
        change 𝟙 _ ≫ ((s.app ⟨X⟩).toFunctor.obj x'.snd).iso.hom ≫ 𝟙 _ ≫
          (incl.app ⟨X⟩).toFunctor.map (𝟙 _ ≫ x'.iso.inv) ≫ 𝟙 _ = _
        erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
      have hα_comp : (f.app ⟨X⟩).toFunctor.map ((α.hom.as.app ⟨X⟩).toNatTrans.app z) ≫
          ((s.app ⟨X⟩).toFunctor.obj x'.snd).iso.hom =
          ((φ.app ⟨X⟩).toFunctor.obj z).iso.hom ≫
            (incl.app ⟨X⟩).toFunctor.map (((β.hom.as.app ⟨X⟩).toNatTrans.app z) ≫ x'.iso.hom) := by
        have h1 : ((s.app ⟨X⟩).toFunctor.obj x'.snd).iso.hom =
            z.iso.hom ≫ (incl.app ⟨X⟩).toFunctor.map x'.iso.hom := by
          erw [hziso, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
        erw [h1, ← Category.assoc, hz, Category.assoc, ← CategoryTheory.Functor.map_comp]
        rfl
      change (f.app ⟨X⟩).toFunctor.map (𝟙 _ ≫ (α.hom.as.app ⟨X⟩).toNatTrans.app z ≫ 𝟙 _) ≫
          𝟙 _ ≫ ((s.app ⟨X⟩).toFunctor.obj x'.snd).iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ ((φ.app ⟨X⟩).toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫
          (incl.app ⟨X⟩).toFunctor.map (𝟙 _ ≫ (β.hom.as.app ⟨X⟩).toNatTrans.app z ≫ 𝟙 _ ≫
            (t.app ⟨X⟩).toFunctor.map (𝟙 _) ≫ x'.iso.hom ≫ 𝟙 _)
      erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id,
        Category.id_comp, Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.id_comp, Category.comp_id]
      exact hα_comp)
  let η : L ⟶ R := TauCeti.Stack.twoFiberProduct.lift φ s a πP eHom
  have hIso : ∀ X : LocallyDiscrete Scheme.{u}ᵒᵖ, ((η.app X).toFunctor).IsEquivalence := by
    rintro ⟨X⟩
    let αIso (z : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} f (t ≫ incl) X) :
        ((φ.app ⟨X⟩).toFunctor.obj z).fst ≅ z.fst :=
      { hom := (α.hom.as.app ⟨X⟩).toNatTrans.app z
        inv := (α.inv.as.app ⟨X⟩).toNatTrans.app z
        hom_inv_id := congrArg (fun m => (m.as.app ⟨X⟩).toNatTrans.app z) α.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨X⟩).toNatTrans.app z) α.inv_hom_id }
    let βIso (z : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} f (t ≫ incl) X) :
        ((φ.app ⟨X⟩).toFunctor.obj z).snd ≅ (t.app ⟨X⟩).toFunctor.obj z.snd :=
      { hom := (β.hom.as.app ⟨X⟩).toNatTrans.app z
        inv := (β.inv.as.app ⟨X⟩).toNatTrans.app z
        hom_inv_id := congrArg (fun m => (m.as.app ⟨X⟩).toNatTrans.app z) β.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨X⟩).toNatTrans.app z) β.inv_hom_id }
    let invF : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} φ s X ⥤
        TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} t
          (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) X :=
      { obj := fun y =>
          ⟨y.fst.snd, y.snd,
            (βIso y.fst).symm ≪≫
              { hom := y.iso.hom.snd
                inv := y.iso.inv.snd
                hom_inv_id := congrArg CategoricalPullback.Hom.snd y.iso.hom_inv_id
                inv_hom_id := congrArg CategoricalPullback.Hom.snd y.iso.inv_hom_id }⟩
        map := fun {y₁ y₂} u =>
          { fst := u.fst.snd
            snd := u.snd
            w := by
              have hβ : (t.app ⟨X⟩).toFunctor.map u.fst.snd ≫ (βIso y₂.fst).inv =
                  (βIso y₁.fst).inv ≫ ((φ.app ⟨X⟩).toFunctor.map u.fst).snd :=
                (β.inv.as.app ⟨X⟩).toNatTrans.naturality u.fst
              have hu : ((φ.app ⟨X⟩).toFunctor.map u.fst).snd ≫ y₂.iso.hom.snd =
                  y₁.iso.hom.snd ≫ ((s.app ⟨X⟩).toFunctor.map u.snd).snd :=
                congrArg CategoricalPullback.Hom.snd u.w
              change (t.app ⟨X⟩).toFunctor.map u.fst.snd ≫ (βIso y₂.fst).inv ≫ y₂.iso.hom.snd =
                ((βIso y₁.fst).inv ≫ y₁.iso.hom.snd) ≫ ((s.app ⟨X⟩).toFunctor.map u.snd).snd
              rw [← Category.assoc, hβ, Category.assoc, hu, Category.assoc] }
        map_id := fun _ => CategoricalPullback.hom_ext rfl rfl
        map_comp := fun _ _ => CategoricalPullback.hom_ext rfl rfl }
    let fwdF : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} t
          (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) X ⥤
        TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} φ s X :=
      (η.app ⟨X⟩).toFunctor
    let unitIso : 𝟭 _ ≅ fwdF ⋙ invF :=
      NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (by
          change (t.app ⟨X⟩).toFunctor.map (𝟙 x.fst) ≫
            ((βIso ((a.app ⟨X⟩).toFunctor.obj x)).inv ≫
              (𝟙 _ ≫ (βIso ((a.app ⟨X⟩).toFunctor.obj x)).hom ≫ 𝟙 _ ≫
                (t.app ⟨X⟩).toFunctor.map (𝟙 _) ≫ x.iso.hom ≫ 𝟙 _)) =
            x.iso.hom ≫ ((s.app ⟨X⟩).toFunctor.map (𝟙 x.snd)).snd
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
            Category.comp_id, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp]))
        (fun _ => CategoricalPullback.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm))
    let counitObj (y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} φ s X) :
        (invF ⋙ fwdF).obj y ≅ y := by
      let z' : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} f (t ≫ incl) X :=
        (a.app ⟨X⟩).toFunctor.obj (invF.obj y)
      have hz'iso : z'.iso.hom =
          ((s.app ⟨X⟩).toFunctor.obj y.snd).iso.hom ≫
            (incl.app ⟨X⟩).toFunctor.map (y.iso.inv.snd ≫ (βIso y.fst).hom) := by
        change 𝟙 _ ≫ ((s.app ⟨X⟩).toFunctor.obj y.snd).iso.hom ≫ 𝟙 _ ≫
          (incl.app ⟨X⟩).toFunctor.map (𝟙 _ ≫ (y.iso.inv.snd ≫ (βIso y.fst).hom)) ≫ 𝟙 _ = _
        erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
      let uz : z' ≅ y.fst := CategoricalPullback.mkIso
        ({ hom := y.iso.inv.fst
           inv := y.iso.hom.fst
           hom_inv_id := congrArg CategoricalPullback.Hom.fst y.iso.inv_hom_id
           inv_hom_id := congrArg CategoricalPullback.Hom.fst y.iso.hom_inv_id } ≪≫ αIso y.fst)
        (Iso.refl y.fst.snd) (by
          change (f.app ⟨X⟩).toFunctor.map (y.iso.inv.fst ≫ (αIso y.fst).hom) ≫ y.fst.iso.hom =
            z'.iso.hom ≫ (incl.app ⟨X⟩).toFunctor.map ((t.app ⟨X⟩).toFunctor.map (𝟙 y.fst.snd))
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
            CategoryTheory.Functor.map_comp, Category.assoc,
            hCompApp X y.fst, ← Category.assoc, y.iso.inv.w, hz'iso,
            CategoryTheory.Functor.map_comp, Category.assoc]
          rfl)
      exact CategoricalPullback.mkIso uz (Iso.refl y.snd) (by
        apply CategoricalPullback.hom_ext
        · have hα : ((φ.app ⟨X⟩).toFunctor.map uz.hom).fst ≫ (αIso y.fst).hom =
              (αIso z').hom ≫ (y.iso.inv.fst ≫ (αIso y.fst).hom) :=
            (α.hom.as.app ⟨X⟩).toNatTrans.naturality uz.hom
          have h2 : ((φ.app ⟨X⟩).toFunctor.map uz.hom).fst = (αIso z').hom ≫ y.iso.inv.fst := by
            have h3 := congrArg (· ≫ (αIso y.fst).inv) hα
            erw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, Category.assoc,
              Iso.hom_inv_id, Category.comp_id] at h3
            exact h3
          have hinv : y.iso.inv.fst ≫ y.iso.hom.fst = 𝟙 _ :=
            congrArg CategoricalPullback.Hom.fst y.iso.inv_hom_id
          change ((φ.app ⟨X⟩).toFunctor.map uz.hom).fst ≫ y.iso.hom.fst =
            (𝟙 _ ≫ (αIso z').hom ≫ 𝟙 _) ≫ ((s.app ⟨X⟩).toFunctor.map (𝟙 y.snd)).fst
          erw [h2, Category.assoc, hinv, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.comp_id, Category.comp_id]
        · have hβ : ((φ.app ⟨X⟩).toFunctor.map uz.hom).snd ≫ (βIso y.fst).hom =
              (βIso z').hom ≫ (t.app ⟨X⟩).toFunctor.map (𝟙 y.fst.snd) :=
            (β.hom.as.app ⟨X⟩).toNatTrans.naturality uz.hom
          have h2 : ((φ.app ⟨X⟩).toFunctor.map uz.hom).snd =
              (βIso z').hom ≫ (βIso y.fst).inv := by
            erw [CategoryTheory.Functor.map_id, Category.comp_id] at hβ
            have h3 := congrArg (· ≫ (βIso y.fst).inv) hβ
            erw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h3
            exact h3
          change ((φ.app ⟨X⟩).toFunctor.map uz.hom).snd ≫ y.iso.hom.snd =
            (𝟙 _ ≫ (βIso z').hom ≫ 𝟙 _ ≫ (t.app ⟨X⟩).toFunctor.map (𝟙 _) ≫
              ((βIso y.fst).inv ≫ y.iso.hom.snd) ≫ 𝟙 _) ≫ ((s.app ⟨X⟩).toFunctor.map (𝟙 y.snd)).snd
          erw [h2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id,
            Category.assoc])
    let counitIso : invF ⋙ fwdF ≅ 𝟭 _ :=
      NatIso.ofComponents counitObj (fun {y₁ y₂} u => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · change ((s.app ⟨X⟩).toFunctor.map u.snd).fst ≫ y₂.iso.inv.fst ≫ (αIso y₂.fst).hom =
              (y₁.iso.inv.fst ≫ (αIso y₁.fst).hom) ≫ u.fst.fst
            have hα' : ((φ.app ⟨X⟩).toFunctor.map u.fst).fst ≫ (αIso y₂.fst).hom =
                (αIso y₁.fst).hom ≫ u.fst.fst :=
              (α.hom.as.app ⟨X⟩).toNatTrans.naturality u.fst
            have hu : ((s.app ⟨X⟩).toFunctor.map u.snd).fst ≫ y₂.iso.inv.fst =
                y₁.iso.inv.fst ≫ ((φ.app ⟨X⟩).toFunctor.map u.fst).fst := by
              have h : ((φ.app ⟨X⟩).toFunctor.map u.fst).fst ≫ y₂.iso.hom.fst =
                  y₁.iso.hom.fst ≫ ((s.app ⟨X⟩).toFunctor.map u.snd).fst :=
                congrArg CategoricalPullback.Hom.fst u.w
              have hinv : y₁.iso.inv.fst ≫ y₁.iso.hom.fst = 𝟙 _ :=
                congrArg CategoricalPullback.Hom.fst y₁.iso.inv_hom_id
              have hinv2 : y₂.iso.hom.fst ≫ y₂.iso.inv.fst = 𝟙 _ :=
                congrArg CategoricalPullback.Hom.fst y₂.iso.hom_inv_id
              calc ((s.app ⟨X⟩).toFunctor.map u.snd).fst ≫ y₂.iso.inv.fst
                  = (y₁.iso.inv.fst ≫ y₁.iso.hom.fst) ≫ ((s.app ⟨X⟩).toFunctor.map u.snd).fst ≫
                      y₂.iso.inv.fst := by rw [hinv, Category.id_comp]
                _ = y₁.iso.inv.fst ≫ (y₁.iso.hom.fst ≫ ((s.app ⟨X⟩).toFunctor.map u.snd).fst) ≫
                      y₂.iso.inv.fst := by simp only [Category.assoc]
                _ = y₁.iso.inv.fst ≫ (((φ.app ⟨X⟩).toFunctor.map u.fst).fst ≫ y₂.iso.hom.fst) ≫
                      y₂.iso.inv.fst := by rw [← h]
                _ = y₁.iso.inv.fst ≫ ((φ.app ⟨X⟩).toFunctor.map u.fst).fst := by
                      rw [Category.assoc, hinv2, Category.comp_id]
            rw [← Category.assoc, hu, Category.assoc, hα', Category.assoc]
          · change u.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ u.fst.snd
            simp
        · change u.snd ≫ 𝟙 _ = 𝟙 _ ≫ u.snd
          simp)
    exact (CategoryTheory.Equivalence.mk fwdF invF unitIso counitIso).isEquivalence_functor
  exact ⟨η.equivalenceOfIsEquivalence, fun _ _ => rfl⟩

private theorem flatPullbackPhiRep_of_fiberEquiv
    {P : BaseHomProperty.{u}} {F G H I : SchPseudofunctor.{u}}
    (f : F ⟶ G) (incl : H ⟶ G) (t : I ⟶ H)
    (hF : IsGroupoidValued F)
    (ht : IsRepresentableWith P t)
    (φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ incl) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl)
    (hFiberEquiv : ∀ (T : Scheme.{u})
      (s : (schemeStack T).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl)),
      ∃ e : Bicategory.Equivalence
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} t
            (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl))
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} φ s),
        ∀ (b : Scheme.{u}ᵒᵖ)
          (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} t
            (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)).obj ⟨b⟩),
          ((e.hom.app ⟨b⟩).toFunctor.obj x).snd = x.snd) :
    IsRepresentableWith P φ := by
  classical
  rcases ht with ⟨hI, hH, hRep⟩
  have hSource : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ incl)) := by
    intro b
    have := hF b
    have := hI b
    infer_instance
  have hTarget : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl) := by
    intro b
    have := hF b
    have := hH b
    infer_instance
  refine ⟨hSource, hTarget, fun T s => ?_⟩
  obtain ⟨R, hR⟩ := hRep T (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)
  obtain ⟨e, hSecond⟩ := hFiberEquiv T s
  let R' : SpaceRep φ s := {
    space := R.space
    isAlgebraicSpace := R.isAlgebraicSpace
    equiv := fun b => R.equiv b ⋙ (e.hom.app ⟨b⟩).toFunctor
    isEquivalence := fun b => by
      exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b)
        (e.isEquivalence_hom_app ⟨b⟩)
    naturality := fun {b b'} u =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (R.naturality u) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (R.equiv b)
          (Cat.Hom.toNatIso (e.hom.naturality u.toLoc)) ≪≫
        (Functor.associator _ _ _).symm
  }
  have hBase : R'.toBase = R.toBase := by
    ext b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
        (((e.hom.app ⟨b⟩).toFunctor.obj ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩))).snd) =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
        ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).snd
    exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b)
      (hSecond b ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)))
  exact ⟨R', by rw [hBase]; exact hR⟩

/-- The base-change map `F ×_G I ⟶ F ×_G H` induced by an etale surjective
representable `t : I ⟶ H` is representable with etale and with surjective
projections, for the canonical lift whose projection isomorphisms are
compatible with the canonical gluing modifications. -/
@[blueprint "flat_pullback_phi_rep"]
theorem flatPullbackPhiRep
    {F G H I : SchPseudofunctor.{u}}
    (f : F ⟶ G) (incl : H ⟶ G) (t : I ⟶ H)
    (hF : IsGroupoidValued F)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ incl) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl)
    (α : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (t ≫ incl))
    (β : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)) ≫ t)
    (hComp : α.hom ▷ f ≫ (twoFibreProductComm.{u, u + 1} f (t ≫ incl)).hom ≫
      (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)) t incl).inv =
      (α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl) f).hom ≫
        φ ◁ (twoFibreProductComm.{u, u + 1} f incl).hom ≫
        (α_ φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) incl).inv ≫ β.hom ▷ incl) :
    IsRepresentableWith (HoldsViaSome @Etale) φ ∧
      IsRepresentableWith (HoldsViaSome @Surjective) φ := by
  have hFiberEquiv : ∀ (T : Scheme.{u})
      (s : (schemeStack T).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl)),
      ∃ e : Bicategory.Equivalence
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} t
            (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl))
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} φ s),
        ∀ (b : Scheme.{u}ᵒᵖ)
          (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} t
            (s ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl)).obj ⟨b⟩),
          ((e.hom.app ⟨b⟩).toFunctor.obj x).snd = x.snd :=
    fun T s => flatPullbackPhiRep_fiberEquiv (P := (schemeStack T).toSchPseudofunctor)
      f incl t φ α β hComp s
  exact ⟨
    flatPullbackPhiRep_of_fiberEquiv f incl t hF htE φ hFiberEquiv,
    flatPullbackPhiRep_of_fiberEquiv f incl t hF htS φ hFiberEquiv⟩

end HodgeAtoms.Stack
