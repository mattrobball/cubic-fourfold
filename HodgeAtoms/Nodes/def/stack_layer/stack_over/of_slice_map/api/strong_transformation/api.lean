module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

/-- On an object of the fibre over `T`, `StackOver.ofSliceMap` preserves the structure map and
applies the slice transformation to the fibre object. -/
theorem StackOver.ofSliceMap_app_obj {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (T : Scheme.{u})
    (x : (StackOver.ofSlice F hFG hFS).X.toSchPseudofunctor.obj ⟨op T⟩) :
    ((StackOver.ofSliceMap hFG hHG hFS hHS α).left.app ⟨op T⟩).toFunctor.obj x =
      ⟨⟨x.1.base, (α.app ⟨op x.1.base⟩).toFunctor.obj x.1.fiber⟩, x.2⟩ := by
  rfl

/-- An invertible modification between two slice strong transformations induces an invertible
modification between their `StackOver.ofSliceMap` extensions. -/
theorem StackOver.ofSliceMap_iso_of_iso {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    {α β : F ⟶ H} (η : α ≅ β) :
    let X : TauCeti.AlgebraicGeometry.StackInGroupoids := (StackOver.ofSlice F hFG hFS).X
    let Y : TauCeti.AlgebraicGeometry.StackInGroupoids := (StackOver.ofSlice H hHG hHS).X
    let f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
      (StackOver.ofSliceMap hFG hHG hFS hHS α).left
    let g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
      (StackOver.ofSliceMap hFG hHG hFS hHS β).left
    Nonempty (f ≅ g) := by
  let onTotal {α β : F ⟶ H} (m : α ⟶ β) :
      Pseudofunctor.CoGrothendieck.map α ⟶ Pseudofunctor.CoGrothendieck.map β :=
    { app := fun x =>
        (Pseudofunctor.CoGrothendieck.ι H x.base).map
          ((m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
      naturality := fun {a b} φ => by
        erw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq,
          Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq]
        ext
        · rfl
        · let χ := φ.base.op.toLoc
          let ma := (m.as.app ⟨op a.base⟩).toNatTrans
          let mb := (m.as.app ⟨op b.base⟩).toNatTrans
          let i := (α.naturality χ).hom.toNatTrans.app b.fiber
          let j := (β.naturality χ).hom.toNatTrans.app b.fiber
          let u := (α.app ⟨op a.base⟩).toFunctor.map φ.fiber
          let v := (β.app ⟨op a.base⟩).toFunctor.map φ.fiber
          let z := (H.map χ).toFunctor.map (mb.app b.fiber)
          have hFace : ma.app ((F.map χ).toFunctor.obj b.fiber) ≫ j = i ≫ z := by
            exact congrArg (fun t => t.toNatTrans.app b.fiber) (m.as.naturality χ)
          change (u ≫ i) ≫ z = (ma.app a.fiber ≫ v ≫ j) ≫ 𝟙 _
          rw [Category.comp_id]
          calc
            (u ≫ i) ≫ z = u ≫ i ≫ z := Category.assoc _ _ _
            _ = u ≫ ma.app ((F.map χ).toFunctor.obj b.fiber) ≫ j :=
              congrArg (u ≫ ·) hFace.symm
            _ = (u ≫ ma.app ((F.map χ).toFunctor.obj b.fiber)) ≫ j :=
              (Category.assoc _ _ _).symm
            _ = (ma.app a.fiber ≫ v) ≫ j :=
              congrArg (· ≫ j) (ma.naturality φ.fiber)
            _ = ma.app a.fiber ≫ v ≫ j := Category.assoc _ _ _ }
  let eHom := onTotal η.hom
  let eInv := onTotal η.inv
  let e : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β :=
    { hom := eHom
      inv := eInv
      hom_inv_id := by
        apply CategoryTheory.NatTrans.ext
        funext x
        dsimp only [NatTrans.comp_app, NatTrans.id_app, eHom, eInv, onTotal]
        erw [← CategoryTheory.Functor.map_comp]
        have h :
            (η.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
              (η.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber = 𝟙 _ :=
          congrArg (fun t => (t.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) η.hom_inv_id
        exact (congrArg ((Pseudofunctor.CoGrothendieck.ι H x.base).map) h).trans
          (CategoryTheory.Functor.map_id _ _)
      inv_hom_id := by
        apply CategoryTheory.NatTrans.ext
        funext x
        dsimp only [NatTrans.comp_app, NatTrans.id_app, eHom, eInv, onTotal]
        erw [← CategoryTheory.Functor.map_comp]
        have h :
            (η.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber ≫
              (η.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber = 𝟙 _ :=
          congrArg (fun t => (t.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) η.inv_hom_id
        exact (congrArg ((Pseudofunctor.CoGrothendieck.ι H x.base).map) h).trans
          (CategoryTheory.Functor.map_id _ _) }
  exact StackOver.ofSliceMap_congr hFG hHG hFS hHS α β e (fun _ => rfl)

/-- Extending the identity strong transformation on the slice yields a morphism coherently
isomorphic to the identity strong transformation on the extended stack. -/
theorem StackOver.ofSliceMap_id_iso {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S)) :
    let X : TauCeti.AlgebraicGeometry.StackInGroupoids := (StackOver.ofSlice F hFG hFS).X
    let f : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      (StackOver.ofSliceMap hFG hFG hFS hFS (Pseudofunctor.StrongTrans.id F)).left
    Nonempty (f ≅ Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents (fun a => Iso.refl a) (fun {a b} φ => by
      refine (Category.comp_id _).trans ?_
      refine Eq.trans ?_ (Category.id_comp _).symm
      apply SliceExtension.hom_ext
      exact Pseudofunctor.CoGrothendieck.map_id_map φ.1)))
    (fun {V V'} h => by
      apply Cat.Hom₂.ext
      ext a
      change 𝟙 _ ≫ ((𝟙 (sliceExtension F) : sliceExtension F ⟶ sliceExtension F).naturality
          h).hom.toNatTrans.app a =
        sliceMapPsi (Pseudofunctor.StrongTrans.id F) h.as.unop a ≫
          ((sliceExtension F).map h).toFunctor.map (𝟙 _)
      erw [Pseudofunctor.StrongTrans.id_naturality_hom_app, CategoryTheory.Functor.map_id]
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      change 𝟙 _ = sliceMapPsi (Pseudofunctor.StrongTrans.id F) h.as.unop a
      symm
      let a' : (totalProj F).Fiber V.as.unop := a
      let f' : Over.mk (h.as.unop ≫ SliceExtension.g a') ⟶
          Over.mk (SliceExtension.g a') := Over.homMk h.as.unop rfl
      let x : F.obj ⟨op (Over.mk (SliceExtension.g a'))⟩ :=
        (SliceExtension.base_eq a').symm ▸ a'.1.fiber
      let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f'
      let cart : d ⟶ a'.1 :=
        Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a'))
          (Pseudofunctor.CoGrothendieck.cartesianLift x f')
      have hCart : (totalProj F).IsStronglyCartesian h.as.unop cart :=
        SliceExtension.cart_isStronglyCartesian (F := F) h.as.unop a'
      refine @SliceExtension.ext_of_cart Scheme.{u} _ S F V'.as.unop
        _ ((SliceExtension.pull h.as.unop).obj a') V.as.unop a'.1 h.as.unop cart hCart _ _ ?_
      erw [sliceMapPsi_fac (Pseudofunctor.StrongTrans.id F) h.as.unop a']
      change (Pseudofunctor.CoGrothendieck.map (𝟙 F)).map cart = 𝟙 _ ≫ cart
      exact (Pseudofunctor.CoGrothendieck.map_id_map cart).trans (Category.id_comp _).symm)⟩

/-- The underlying strong transformation of `StackOver.ofSliceMap α` is `sliceExtensionMap α`. -/
theorem StackOver.ofSliceMap_left {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    (StackOver.ofSliceMap hFG hHG hFS hHS α).left = sliceExtensionMap α := by
  have happ : ∀ V, ((StackOver.ofSliceMap hFG hHG hFS hHS α).left).app V =
      (sliceExtensionMap α).app V := fun V => rfl
  -- (proof continues below)
  have hnat : ∀ {a b} (m : a ⟶ b) (x : (sliceExtension F).obj a),
      HEq ((((StackOver.ofSliceMap hFG hHG hFS hHS α).left).naturality m).hom.toNatTrans.app x)
        (((sliceExtensionMap α).naturality m).hom.toNatTrans.app x) :=
    fun m x => heq_of_eq rfl
  cases hL : (StackOver.ofSliceMap hFG hHG hFS hHS α).left with
  | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases hR : sliceExtensionMap α with
    | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
      rw [hL, hR] at happ hnat
      have happ' : app₁ = app₂ := funext happ
      subst happ'
      congr 1
      funext a b m
      apply Iso.ext
      apply Cat.Hom₂.ext
      ext x
      exact eq_of_heq (hnat m x)

/-- The extension of a composite is the composite of the extensions. -/
private noncomputable def sliceMapCompEqIso {S : Scheme.{u}}
    {F₁ F₂ F₃ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (h₁ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₁.obj ⟨U⟩))
    (h₂ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₂.obj ⟨U⟩))
    (h₃ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₃.obj ⟨U⟩))
    (hs₁ : F₁.IsStack (Scheme.fppfTopology.over S))
    (hs₂ : F₂.IsStack (Scheme.fppfTopology.over S))
    (hs₃ : F₃.IsStack (Scheme.fppfTopology.over S))
    (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) :
    sliceExtensionMap a ≫ sliceExtensionMap b ≅ sliceExtensionMap (a ≫ b) :=
  StackOver.ofSliceMapComp h₁ h₂ h₃ hs₁ hs₂ hs₃ a b (a ≫ b)
    (Pseudofunctor.CoGrothendieck.mapCompIso a b).symm (fun _ => rfl)

private theorem sliceMapCompEqIso_hom_app {S : Scheme.{u}}
    {F₁ F₂ F₃ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (h₁ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₁.obj ⟨U⟩))
    (h₂ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₂.obj ⟨U⟩))
    (h₃ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₃.obj ⟨U⟩))
    (hs₁ : F₁.IsStack (Scheme.fppfTopology.over S))
    (hs₂ : F₂.IsStack (Scheme.fppfTopology.over S))
    (hs₃ : F₃.IsStack (Scheme.fppfTopology.over S))
    (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) (T : Scheme.{u}) (x : (sliceExtension F₁).obj ⟨op T⟩) :
    ((sliceMapCompEqIso h₁ h₂ h₃ hs₁ hs₂ hs₃ a b).hom.as.app ⟨op T⟩).toNatTrans.app x =
      𝟙 (((sliceExtensionMap a ≫ sliceExtensionMap b).app ⟨op T⟩).toFunctor.obj x) :=
  SliceExtension.hom_ext rfl

private theorem sliceMapCompEqIso_inv_app {S : Scheme.{u}}
    {F₁ F₂ F₃ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (h₁ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₁.obj ⟨U⟩))
    (h₂ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₂.obj ⟨U⟩))
    (h₃ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F₃.obj ⟨U⟩))
    (hs₁ : F₁.IsStack (Scheme.fppfTopology.over S))
    (hs₂ : F₂.IsStack (Scheme.fppfTopology.over S))
    (hs₃ : F₃.IsStack (Scheme.fppfTopology.over S))
    (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) (T : Scheme.{u}) (x : (sliceExtension F₁).obj ⟨op T⟩) :
    ((sliceMapCompEqIso h₁ h₂ h₃ hs₁ hs₂ hs₃ a b).inv.as.app ⟨op T⟩).toNatTrans.app x =
      𝟙 (((sliceExtensionMap a ≫ sliceExtensionMap b).app ⟨op T⟩).toFunctor.obj x) := by
  have h : ((sliceMapCompEqIso h₁ h₂ h₃ hs₁ hs₂ hs₃ a b).hom.as.app ⟨op T⟩).toNatTrans.app x ≫
      ((sliceMapCompEqIso h₁ h₂ h₃ hs₁ hs₂ hs₃ a b).inv.as.app ⟨op T⟩).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app x)
      (sliceMapCompEqIso h₁ h₂ h₃ hs₁ hs₂ hs₃ a b).hom_inv_id
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
    (sliceMapCompEqIso_hom_app h₁ h₂ h₃ hs₁ hs₂ hs₃ a b T x).symm).trans h)

/-- The commutation cell for a slice 2-fibre product after slice extension: the first
projection followed by the first map is isomorphic to the second projection followed by
the second map. -/
noncomputable def sliceExtensionMap_twoFiberProduct_commIso {S : Scheme.{u}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ H) (β : G ⟶ H)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFs : F.IsStack (Scheme.fppfTopology.over S))
    (hGs : G.IsStack (Scheme.fppfTopology.over S))
    (hHs : H.IsStack (Scheme.fppfTopology.over S))
    (hT : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨U⟩))
    (hTs : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).IsStack
      (Scheme.fppfTopology.over S)) :
    sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) ≫
        sliceExtensionMap α ≅
      sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) ≫
        sliceExtensionMap β :=
  sliceMapCompEqIso hT hF hH hTs hFs hHs (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) α ≪≫
    sliceMapIso hH
      (coGrothendieckMapIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} α β))
      (by intro x; rw [coGrothendieckMapIso_hom_app]; rfl) ≪≫
    (sliceMapCompEqIso hT hG hH hTs hGs hHs (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β)
      β).symm

/-- The first projection followed by the first map, applied to a fibre object over `g`,
is the fibre inclusion of the first component mapped by the first map. -/
theorem sliceExtensionMap_twoFiberProduct_fst_inclFibre {S : Scheme.{u}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ H) (β : G ⟶ H)
    (T : Scheme.{u}) (g : T ⟶ S)
    (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) ≫
        sliceExtensionMap α).app ⟨op T⟩).toFunctor.obj ((inclFibre (F :=
          TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k) =
      (inclFibre (F := H) T g).obj ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj k.fst) := by
  change ((sliceExtensionMap α).app ⟨op T⟩).toFunctor.obj
      (((sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)).app
        ⟨op T⟩).toFunctor.obj ((inclFibre (F :=
          TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k)) =
    (inclFibre (F := H) T g).obj ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj k.fst)
  exact (congrArg ((sliceExtensionMap α).app ⟨op T⟩).toFunctor.obj
    (Functor.congr_obj (sliceMap_inclFibre_eq
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) T g) k)).trans
    (Functor.congr_obj (sliceMap_inclFibre_eq α T g)
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β).app ⟨op (Over.mk g)⟩).toFunctor.obj k))

/-- The second projection followed by the second map, applied to a fibre object over `g`,
is the fibre inclusion of the second component mapped by the second map. -/
theorem sliceExtensionMap_twoFiberProduct_snd_inclFibre {S : Scheme.{u}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ H) (β : G ⟶ H)
    (T : Scheme.{u}) (g : T ⟶ S)
    (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) ≫
        sliceExtensionMap β).app ⟨op T⟩).toFunctor.obj ((inclFibre (F :=
          TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k) =
      (inclFibre (F := H) T g).obj ((β.app ⟨op (Over.mk g)⟩).toFunctor.obj k.snd) := by
  change ((sliceExtensionMap β).app ⟨op T⟩).toFunctor.obj
      (((sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β)).app
        ⟨op T⟩).toFunctor.obj ((inclFibre (F :=
          TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k)) =
    (inclFibre (F := H) T g).obj ((β.app ⟨op (Over.mk g)⟩).toFunctor.obj k.snd)
  exact (congrArg ((sliceExtensionMap β).app ⟨op T⟩).toFunctor.obj
    (Functor.congr_obj (sliceMap_inclFibre_eq
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) T g) k)).trans
    (Functor.congr_obj (sliceMap_inclFibre_eq β T g)
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).app ⟨op (Over.mk g)⟩).toFunctor.obj k))

/-- The component of the commutation cell at an object of the slice fibre over `g` is the
fibre inclusion of the object's structure isomorphism. -/
theorem sliceExtensionMap_twoFiberProduct_commIso_hom_app_inclFibre {S : Scheme.{u}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ H) (β : G ⟶ H)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFs : F.IsStack (Scheme.fppfTopology.over S))
    (hGs : G.IsStack (Scheme.fppfTopology.over S))
    (hHs : H.IsStack (Scheme.fppfTopology.over S))
    (hT : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨U⟩))
    (hTs : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).IsStack
      (Scheme.fppfTopology.over S))
    (T : Scheme.{u}) (g : T ⟶ S)
    (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMap_twoFiberProduct_commIso α β hF hG hH hFs hGs hHs hT hTs).hom.as.app
        ⟨op T⟩).toNatTrans.app ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)
          T g).obj k) =
      eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g k) ≫
        (inclFibre (F := H) T g).map k.iso.hom ≫
        eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g k).symm := by
  have e₁ := sliceMapCompEqIso_hom_app hT hF hH hTs hFs hHs
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) α T
    ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k)
  have e₂ := sliceMapCompEqIso_inv_app hT hG hH hTs hGs hHs
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) β T
    ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k)
  have e₃ : ((sliceMapIso hH
      (coGrothendieckMapIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} α β))
      (by intro x; rw [coGrothendieckMapIso_hom_app]; rfl)).hom.as.app ⟨op T⟩).toNatTrans.app
        ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k) =
      (inclFibre (F := H) T g).map k.iso.hom :=
    SliceExtension.hom_ext (coGrothendieckMapIso_hom_app _ _)
  exact congrArg₂ (· ≫ ·) e₁ (congrArg₂ (· ≫ ·) e₃ e₂)

/-- The slice extension of a 2-fibre product square of slice stacks is a 2-Cartesian
square of the extended stacks: the comparison functor is an equivalence on every
fibre, since every fibre object is an `inclFibre` object, `inclFibre` is full and
faithful, and two fibre objects joined by an isomorphism have the same structure
map. -/
private theorem assoc_chain_six {C : Type*} [CategoryTheory.Category C] {A B D E F G H : C}
    (ef : A ⟶ B) (e1 : B ⟶ D) (x : D ⟶ E) (e2 : E ⟶ F) (es : F ⟶ G) (cg : G ⟶ H) :
    ef ≫ e1 ≫ x ≫ e2 ≫ es ≫ cg = (ef ≫ (e1 ≫ x ≫ e2) ≫ es) ≫ cg := by
  simp only [CategoryTheory.Category.assoc]

private theorem sliceExtensionMap_twoFiberProduct_fibre_isEquivalence {S : Scheme.{u}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ H) (β : G ⟶ H)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFs : F.IsStack (Scheme.fppfTopology.over S))
    (hGs : G.IsStack (Scheme.fppfTopology.over S))
    (hHs : H.IsStack (Scheme.fppfTopology.over S))
    (hT : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨U⟩))
    (hTs : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).IsStack
      (Scheme.fppfTopology.over S)) (T : Scheme.{u}) :
    ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      ((sliceExtensionMap α).app ⟨op T⟩).toFunctor
      ((sliceExtensionMap β).app ⟨op T⟩).toFunctor _).obj
      { fst := ((sliceExtensionMap
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)).app ⟨op T⟩).toFunctor
        snd := ((sliceExtensionMap
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β)).app ⟨op T⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (sliceExtensionMap_twoFiberProduct_commIso α β hF hG hH hFs hGs hHs hT hTs)
          ⟨op T⟩) }).IsEquivalence := by
    -- abbreviations for the four fibre functors at `T`
    set pT := ((sliceExtensionMap
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)).app ⟨op T⟩).toFunctor with hpT
    set qT := ((sliceExtensionMap
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β)).app ⟨op T⟩).toFunctor with hqT
    set fT := ((sliceExtensionMap α).app ⟨op T⟩).toFunctor with hfT
    set gT := ((sliceExtensionMap β).app ⟨op T⟩).toFunctor with hgT
    set commIso := sliceExtensionMap_twoFiberProduct_commIso α β hF hG hH hFs hGs hHs hT hTs
      with hcommIso
    set L := (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback fT gT _).obj
      { fst := pT
        snd := qT
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commIso ⟨op T⟩) } with hL
    have hLiso : ∀ a, (L.obj a).iso.hom =
        ((commIso).hom.as.app ⟨op T⟩).toNatTrans.app a := by
      intro a
      show ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commIso ⟨op T⟩)).app a).hom =
        ((commIso).hom.as.app ⟨op T⟩).toNatTrans.app a
      rw [show ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commIso ⟨op T⟩)).app a).hom =
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commIso ⟨op T⟩)).hom.app a from rfl,
        Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hcancel : ∀ {X : (sliceExtension F).obj ⟨op T⟩} (hh : X = X), eqToHom hh = 𝟙 X := by
      intro X hh
      rw [show hh = rfl from Subsingleton.elim _ _]
      exact eqToHom_refl _ _
    -- every fibre object is an `inclFibre` object
    have hpresent : ∀ {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (a : (sliceExtension P).obj ⟨op T⟩),
        ∃ (g : T ⟶ S) (k : P.obj ⟨op (Over.mk g)⟩),
          a = (inclFibre (F := P) T g).obj k := by
      intro P a
      refine ⟨SliceExtension.g a, (SliceExtension.base_eq a).symm ▸ a.1.fiber, ?_⟩
      have hmk : (inclFibre (F := P) T (SliceExtension.g a)).obj
          ((SliceExtension.base_eq a).symm ▸ a.1.fiber) =
          SliceExtension.mk (SliceExtension.g a)
            ((SliceExtension.base_eq a).symm ▸ a.1.fiber) := rfl
      rw [hmk]
      exact (SliceExtension.mk_eta a).symm
    -- `sliceExtensionMap` on `inclFibre` objects and morphisms
    have hslice_obj : ∀ {P Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (γ : P ⟶ Q) (g : T ⟶ S) (k : P.obj ⟨op (Over.mk g)⟩),
        ((sliceExtensionMap γ).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := P) T g).obj k) =
          (inclFibre (F := Q) T g).obj ((γ.app ⟨op (Over.mk g)⟩).toFunctor.obj k) :=
      fun γ g k => Functor.congr_obj (sliceMap_inclFibre_eq γ T g) k
    have hslice_map : ∀ {P Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (γ : P ⟶ Q) (g : T ⟶ S) {k k' : P.obj ⟨op (Over.mk g)⟩} (φ : k ⟶ k'),
        ((sliceExtensionMap γ).app ⟨op T⟩).toFunctor.map ((inclFibre (F := P) T g).map φ) =
          (inclFibre (F := Q) T g).map ((γ.app ⟨op (Over.mk g)⟩).toFunctor.map φ) :=
      by
        intro P Q γ g k k' φ
        have hgen : ∀ {F₁ F₂ : (↑(P.obj ⟨op (Over.mk g)⟩) ⥤
            ↑((sliceExtension Q).obj ⟨op T⟩))} (h : F₁ = F₂) {x y} (ψ : x ⟶ y),
            HEq (F₁.map ψ) (F₂.map ψ) := by
          intro F₁ F₂ h x y ψ
          subst h
          exact HEq.rfl
        exact eq_of_heq (hgen (sliceMap_inclFibre_eq γ T g) φ)
    have hfst_obj : ∀ (g : T ⟶ S)
        (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨op (Over.mk g)⟩),
        pT.obj ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k) =
          (inclFibre (F := F) T g).obj k.fst :=
      fun g k => Functor.congr_obj
        (sliceMap_inclFibre_eq (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) T g) k
    have hsnd_obj : ∀ (g : T ⟶ S)
        (k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨op (Over.mk g)⟩),
        qT.obj ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).obj k) =
          (inclFibre (F := G) T g).obj k.snd :=
      fun g k => Functor.congr_obj
        (sliceMap_inclFibre_eq (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) T g) k
    have hfst_map : ∀ (g : T ⟶ S)
        {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨op (Over.mk g)⟩}
        (φ : k ⟶ k'),
        pT.map ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).map φ) =
          (inclFibre (F := F) T g).map φ.fst :=
      fun g {k k'} φ => hslice_map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) g φ
    have hsnd_map : ∀ (g : T ⟶ S)
        {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨op (Over.mk g)⟩}
        (φ : k ⟶ k'),
        qT.map ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g).map φ) =
          (inclFibre (F := G) T g).map φ.snd :=
      fun g {k k'} φ => hslice_map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) g φ
    haveI : L.Faithful := ⟨fun {a a' u v} h => by
      have hf : pT.map u = pT.map v := congrArg
        CategoryTheory.Limits.CategoricalPullback.Hom.fst h
      have hs : qT.map u = qT.map v := congrArg
        CategoryTheory.Limits.CategoricalPullback.Hom.snd h
      obtain ⟨ga, ka, rfl⟩ := hpresent a
      obtain ⟨ga', ka', rfl⟩ := hpresent a'
      haveI : IsGroupoid ((sliceExtension
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)).obj ⟨op T⟩) :=
        sliceExtension_isGroupoid hT T
      haveI : IsIso u := IsGroupoid.all_isIso u
      have hgg : ga = ga' := eq_of_inclFibre_iso (@asIso _ _ _ _ _ (IsGroupoid.all_isIso u))
      subst hgg
      obtain ⟨φ, hφ⟩ := (inclFibre
        (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T ga).map_surjective u
      obtain ⟨ψ, hψ⟩ := (inclFibre
        (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T ga).map_surjective v
      have hfst : φ.fst = ψ.fst := by
        apply (inclFibre (F := F) T ga).map_injective
        rw [← hfst_map ga φ, ← hfst_map ga ψ, hφ, hψ]
        exact hf
      have hsnd : φ.snd = ψ.snd := by
        apply (inclFibre (F := G) T ga).map_injective
        rw [← hsnd_map ga φ, ← hsnd_map ga ψ, hφ, hψ]
        exact hs
      have hφψ : φ = ψ := CategoryTheory.Limits.CategoricalPullback.hom_ext hfst hsnd
      rw [← hφ, ← hψ, hφψ]⟩
    haveI : L.Full := ⟨fun {a a'} θ => by
      obtain ⟨ga, ka, rfl⟩ := hpresent a
      obtain ⟨ga', ka', rfl⟩ := hpresent a'
      haveI : IsGroupoid ((sliceExtension F).obj ⟨op T⟩) := sliceExtension_isGroupoid hF T
      haveI : IsGroupoid ((sliceExtension G).obj ⟨op T⟩) := sliceExtension_isGroupoid hG T
      haveI : IsIso θ.fst := IsGroupoid.all_isIso θ.fst
      haveI : IsIso θ.snd := IsGroupoid.all_isIso θ.snd
      set iθf : (inclFibre (F := F) T ga).obj ka.fst ≅ (inclFibre (F := F) T ga').obj ka'.fst :=
        (eqToIso (hfst_obj ga ka)).symm ≪≫
          @asIso _ _ _ _ _ (IsGroupoid.all_isIso θ.fst) ≪≫ eqToIso (hfst_obj ga' ka') with hiθf
      set iθs : (inclFibre (F := G) T ga).obj ka.snd ≅ (inclFibre (F := G) T ga').obj ka'.snd :=
        (eqToIso (hsnd_obj ga ka)).symm ≪≫
          @asIso _ _ _ _ _ (IsGroupoid.all_isIso θ.snd) ≪≫ eqToIso (hsnd_obj ga' ka') with hiθs
      have hθf : iθf.hom = θ.fst := by
        have e1 : eqToHom (hfst_obj ga ka).symm = 𝟙 _ := eqToHom_refl _ _
        have e2 : eqToHom (hfst_obj ga' ka') = 𝟙 _ := eqToHom_refl _ _
        show eqToHom (hfst_obj ga ka).symm ≫ θ.fst ≫ eqToHom (hfst_obj ga' ka') = θ.fst
        exact ((congrArg (eqToHom (hfst_obj ga ka).symm ≫ ·)
          (congrArg (θ.fst ≫ ·) e2)).trans
          (congrArg (eqToHom (hfst_obj ga ka).symm ≫ ·) (Category.comp_id θ.fst))).trans
          (by rw [e1]; exact Category.id_comp _)
      have hθs : iθs.hom = θ.snd := by
        have e1 : eqToHom (hsnd_obj ga ka).symm = 𝟙 _ := eqToHom_refl _ _
        have e2 : eqToHom (hsnd_obj ga' ka') = 𝟙 _ := eqToHom_refl _ _
        show eqToHom (hsnd_obj ga ka).symm ≫ θ.snd ≫ eqToHom (hsnd_obj ga' ka') = θ.snd
        exact ((congrArg (eqToHom (hsnd_obj ga ka).symm ≫ ·)
          (congrArg (θ.snd ≫ ·) e2)).trans
          (congrArg (eqToHom (hsnd_obj ga ka).symm ≫ ·) (Category.comp_id θ.snd))).trans
          (by rw [e1]; exact Category.id_comp _)
      have hgg : ga = ga' := eq_of_inclFibre_iso iθf
      subst hgg
      obtain ⟨φf, hφf⟩ := (inclFibre (F := F) T ga).map_surjective iθf.hom
      obtain ⟨φs, hφs⟩ := (inclFibre (F := G) T ga).map_surjective iθs.hom
      have hw' : (α.app ⟨op (Over.mk ga)⟩).toFunctor.map φf ≫ ka'.iso.hom =
          ka.iso.hom ≫ (β.app ⟨op (Over.mk ga)⟩).toFunctor.map φs := by
        apply (inclFibre (F := H) T ga).map_injective
        have hθw := θ.w
        rw [hLiso ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T ga).obj ka'),
          hLiso ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T ga).obj ka)] at hθw
        rw [sliceExtensionMap_twoFiberProduct_commIso_hom_app_inclFibre α β hF hG hH hFs hGs
            hHs hT hTs T ga ka,
          sliceExtensionMap_twoFiberProduct_commIso_hom_app_inclFibre α β hF hG hH hFs hGs
            hHs hT hTs T ga ka'] at hθw
        simp only [Functor.map_comp, ← hslice_map α ga φf, ← hslice_map β ga φs, hφf, hφs,
          hθf, hθs]
        simp only [Category.assoc, eqToHom_trans, eqToHom_map, ← hθf, ← hφf, ← hθs, ← hφs,
          hslice_map α ga φf, hslice_map β ga φs] at hθw ⊢
        have er1 : eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T ga ka') =
            𝟙 _ := eqToHom_refl _ _
        have er2 : eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T ga ka').symm =
            𝟙 _ := eqToHom_refl _ _
        have er3 : eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T ga ka) =
            𝟙 _ := eqToHom_refl _ _
        have er4 : eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T ga ka).symm =
            𝟙 _ := eqToHom_refl _ _
        simp only [er1, er2, er3, er4] at hθw
        exact ((((congrArg ((inclFibre (F := H) T ga).map
              ((α.app ⟨op (Over.mk ga)⟩).toFunctor.map φf) ≫ ·)
            ((Category.id_comp _).trans (Category.comp_id _))).symm).trans
          (congrArg (· ≫ 𝟙 _ ≫ (inclFibre (F := H) T ga).map ka'.iso.hom ≫ 𝟙 _)
            (hslice_map α ga φf).symm)).trans hθw).trans
          ((congrArg (· ≫ gT.map ((inclFibre (F := G) T ga).map φs))
            ((Category.id_comp _).trans (Category.comp_id _))).trans
            (congrArg ((inclFibre (F := H) T ga).map ka.iso.hom ≫ ·) (hslice_map β ga φs)))
      exact ⟨(inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T ga).map
        ⟨φf, φs, hw'⟩, CategoryTheory.Limits.CategoricalPullback.hom_ext
          ((hfst_map ga ⟨φf, φs, hw'⟩).trans (hφf.trans hθf))
          ((hsnd_map ga ⟨φf, φs, hw'⟩).trans (hφs.trans hθs))⟩⟩
    haveI : L.EssSurj := ⟨fun x => by
      obtain ⟨g1, y1, hy⟩ := hpresent x.fst
      obtain ⟨g2, z1, hz⟩ := hpresent x.snd
      have e1 : fT.obj x.fst =
          (inclFibre (F := H) T g1).obj ((α.app ⟨op (Over.mk g1)⟩).toFunctor.obj y1) := by
        rw [hy]
        exact hslice_obj α g1 y1
      have e2 : gT.obj x.snd =
          (inclFibre (F := H) T g2).obj ((β.app ⟨op (Over.mk g2)⟩).toFunctor.obj z1) := by
        rw [hz]
        exact hslice_obj β g2 z1
      let i' : (inclFibre (F := H) T g1).obj ((α.app ⟨op (Over.mk g1)⟩).toFunctor.obj y1) ≅
          (inclFibre (F := H) T g2).obj ((β.app ⟨op (Over.mk g2)⟩).toFunctor.obj z1) :=
        (eqToIso e1).symm ≪≫ x.iso ≪≫ eqToIso e2
      have hgg : g1 = g2 := eq_of_inclFibre_iso i'
      subst hgg
      let i2 : (α.app ⟨op (Over.mk g1)⟩).toFunctor.obj y1 ≅
          (β.app ⟨op (Over.mk g1)⟩).toFunctor.obj z1 :=
        (inclFibre (F := H) T g1).preimageIso i'
      have hi2 : (inclFibre (F := H) T g1).mapIso i2 = i' := by
        ext <;> simp [i2]
      refine ⟨(inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g1).obj
        ⟨y1, z1, i2⟩, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso
          (eqToIso ((hfst_obj g1 ⟨y1, z1, i2⟩).trans hy.symm))
          (eqToIso ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)) ?_⟩⟩
      rw [hLiso ((inclFibre (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) T g1).obj
        ⟨y1, z1, i2⟩)]
      simp only [eqToIso.hom]
      rw [sliceExtensionMap_twoFiberProduct_commIso_hom_app_inclFibre α β hF hG hH hFs hGs
        hHs hT hTs T g1 ⟨y1, z1, i2⟩]
      have hi2h : (inclFibre (F := H) T g1).map i2.hom =
          eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2 := congrArg Iso.hom hi2
      rw [hi2h]
      have hA4 : eqToHom ((sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1
            ⟨y1, z1, i2⟩).trans e1.symm) ≫ x.iso.hom ≫
          eqToHom (e2.trans ((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1
            ⟨y1, z1, i2⟩).symm.trans
            (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)))) =
        (eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫
            (eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2) ≫
            eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1
              ⟨y1, z1, i2⟩).symm) ≫
          gT.map (eqToHom ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)) := by
        have step1 : eqToHom ((sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩).trans e1.symm) ≫ x.iso.hom ≫ eqToHom (e2.trans ((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm.trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)))) =
            eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom (e2.trans ((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm.trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)))) := by
          rw [← eqToHom_trans (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) e1.symm]
          exact (Category.assoc (eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩)) (eqToHom e1.symm) (x.iso.hom ≫ (eqToHom (e2.trans (((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm.trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm))))))))
        have step2 : eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom (e2.trans ((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm.trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)))) =
            eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2 ≫ eqToHom ((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm.trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm))) := by
          exact congrArg (fun y => eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ y) ((eqToHom_trans e2 ((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm.trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)))).symm)
        have step3 : eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2 ≫ eqToHom ((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm.trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm))) =
            eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2 ≫ eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm ≫ eqToHom (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)) := by
          exact congrArg (fun y => eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2 ≫ y) ((eqToHom_trans (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm))).symm)
        exact step1.trans (step2.trans (step3.trans ((congrArg (fun y => eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2 ≫ eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm ≫ y) (eqToHom_map gT ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)).symm).trans (assoc_chain_six (eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩)) (eqToHom e1.symm) (x.iso.hom) (eqToHom e2) (eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm) (gT.map (eqToHom ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)))))))
      set ef := eqToHom (sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩) with hef
      set es := eqToHom (sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm with hes
      set cg := gT.map (eqToHom ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)) with hcg
      have step5 : ef ≫ eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2 ≫ es ≫ cg =
          (ef ≫ (eqToHom e1.symm ≫ x.iso.hom ≫ eqToHom e2) ≫ es) ≫ cg := by
        exact assoc_chain_six ef (eqToHom e1.symm) x.iso.hom (eqToHom e2) es cg
      exact ((congrArg (· ≫ x.iso.hom) ((congrArg fT.map (eqToIso.hom _)).trans (eqToHom_map fT _))).trans
        (congrArg (· ≫ x.iso.hom) (rfl : eqToHom (congrArg fT.obj ((hfst_obj g1 ⟨y1, z1, i2⟩).trans hy.symm)) = eqToHom ((sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩).trans e1.symm)))).trans
        (((congrArg (eqToHom ((sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩).trans e1.symm) ≫ x.iso.hom ≫ ·) (eqToHom_refl _ (e2.trans (((sliceExtensionMap_twoFiberProduct_snd_inclFibre α β T g1 ⟨y1, z1, i2⟩).symm).trans (congrArg gT.obj ((hsnd_obj g1 ⟨y1, z1, i2⟩).trans hz.symm)))))).trans (congrArg (eqToHom ((sliceExtensionMap_twoFiberProduct_fst_inclFibre α β T g1 ⟨y1, z1, i2⟩).trans e1.symm) ≫ ·) (Category.comp_id x.iso.hom))).symm.trans hA4)
      ⟩
    exact {}

noncomputable def sliceExtensionMap_twoFiberProduct_isTwoCartesian {S : Scheme.{u}}
    {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (α : F ⟶ H) (β : G ⟶ H)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFs : F.IsStack (Scheme.fppfTopology.over S))
    (hGs : G.IsStack (Scheme.fppfTopology.over S))
    (hHs : H.IsStack (Scheme.fppfTopology.over S))
    (hT : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj ⟨U⟩))
    (hTs : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).IsStack
      (Scheme.fppfTopology.over S)) :
    TwoCartesianSquare (sliceExtensionMap α) (sliceExtensionMap β) where
  isGroupoidValued_source := fun T => sliceExtension_isGroupoid hF T
  isGroupoidValued_target := fun T => sliceExtension_isGroupoid hH T
  isGroupoidValued_base := fun T => sliceExtension_isGroupoid hG T
  apex := sliceExtension (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)
  fst := sliceExtensionMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)
  snd := sliceExtensionMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β)
  comm := sliceExtensionMap_twoFiberProduct_commIso α β hF hG hH hFs hGs hHs hT hTs
  isEquivalence := fun ⟨T⟩ => sliceExtensionMap_twoFiberProduct_fibre_isEquivalence α β hF hG hH hFs hGs hHs hT hTs T

end HodgeAtoms.Stack
