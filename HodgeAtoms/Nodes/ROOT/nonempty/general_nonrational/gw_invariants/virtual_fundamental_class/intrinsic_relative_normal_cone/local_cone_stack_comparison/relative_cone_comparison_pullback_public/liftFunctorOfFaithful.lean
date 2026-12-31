module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.liftIsoOfFaithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_id_ext
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Thin
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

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

/-- Fibrewise lifted functor `K.obj V ⥤ L₁.obj V`. -/
def liftFunctorOfFaithful (V : LocallyDiscrete Cᵒᵖ)
    (SameBase : L₁.obj V → L₁.obj V → Prop)
    (hFaithful : ∀ {a b : L₁.obj V} {φ ψ : a ⟶ b},
      (π.app V).toFunctor.map φ = (π.app V).toFunctor.map ψ → φ = ψ)
    (hLiftHom : ∀ {a b : L₁.obj V}, SameBase a b →
      ∀ ψ : (π.app V).toFunctor.obj a ⟶ (π.app V).toFunctor.obj b,
        { φ : a ⟶ b // (π.app V).toFunctor.map φ = ψ })
    (objLift : K.obj V → L₁.obj V)
    (objIso : ∀ x : K.obj V, (π.app V).toFunctor.obj (objLift x) ≅ (α.app V).toFunctor.obj x)
    (hSameMap : ∀ {x y : K.obj V}, (x ⟶ y) → SameBase (objLift x) (objLift y)) :
    K.obj V ⥤ L₁.obj V :=
  letI : (π.app V).toFunctor.Faithful := ⟨fun h => hFaithful h⟩
  let F : K.obj V ⥤ L₂.obj V :=
    (α.app V).toFunctor.copyObj
      (fun x => (π.app V).toFunctor.obj (objLift x))
      (fun x => (objIso x).symm)
  Functor.Faithful.div F (π.app V).toFunctor objLift (fun _ => rfl)
    (fun u => (hLiftHom (hSameMap u) (F.map u)).1)
    (fun {_ _} {u} => heq_of_eq (hLiftHom (hSameMap u) (F.map u)).2)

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

lemma liftFunctorOfFaithful_map (V : LocallyDiscrete Cᵒᵖ) {x y : K.obj V} (u : x ⟶ y) :
    (π.app V).toFunctor.map
        ((liftFunctorOfFaithful π α V (SameBase V) (hFaithful V) (hLiftHom V)
          (objLift V) (objIso V) (hSameMap V)).map u) =
      (objIso V x).hom ≫ (α.app V).toFunctor.map u ≫ (objIso V y).inv :=
  (hLiftHom V _ _).2

/-- Naturality component isomorphism for the lifted strong transformation, assuming each
component of `π` is faithful on all morphisms and morphisms between `SameBase`-related objects
lift along it. -/
def liftNatCompOfFaithful {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V') (x : K.obj V) :
    (liftFunctorOfFaithful π α V' (SameBase V') (hFaithful V') (hLiftHom V')
      (objLift V') (objIso V') (hSameMap V')).obj
        ((K.map f).toFunctor.obj x) ≅
      (L₁.map f).toFunctor.obj
        ((liftFunctorOfFaithful π α V (SameBase V) (hFaithful V) (hLiftHom V)
          (objLift V) (objIso V) (hSameMap V)).obj x) :=
  letI : (π.app V').toFunctor.Faithful := ⟨fun h => hFaithful V' h⟩
  liftIsoOfFaithful (π.app V').toFunctor (SameBase V') (hSymm V')
    (fun hab ψ => ⟨(hLiftHom V' hab ψ).1, (hLiftHom V' hab ψ).2⟩) (hSameNat f x)
    (objIso V' ((K.map f).toFunctor.obj x) ≪≫
      (Cat.Hom.toNatIso (α.naturality f)).app x ≪≫
      (L₂.map f).toFunctor.mapIso (objIso V x).symm ≪≫
      ((Cat.Hom.toNatIso (π.naturality f)).app (objLift V x)).symm)

lemma liftNatCompOfFaithful_map {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V') (x : K.obj V) :
    (π.app V').toFunctor.map
        (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
          hSameMap hSameNat f x).hom =
      (objIso V' ((K.map f).toFunctor.obj x)).hom ≫
        (α.naturality f).hom.toNatTrans.app x ≫
        (L₂.map f).toFunctor.map (objIso V x).inv ≫
        (π.naturality f).inv.toNatTrans.app (objLift V x) := by
  dsimp only [liftNatCompOfFaithful, liftIsoOfFaithful]
  exact Exists.choose_spec (p := fun φ => (π.app V').toFunctor.map φ = _) _

lemma liftNatCompOfFaithful_natural {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V')
    {x y : K.obj V} (u : x ⟶ y) :
    (liftFunctorOfFaithful π α V' (SameBase V') (hFaithful V') (hLiftHom V')
      (objLift V') (objIso V') (hSameMap V')).map
          ((K.map f).toFunctor.map u) ≫
        (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
          hSameMap hSameNat f y).hom =
      (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
          hSameMap hSameNat f x).hom ≫
        (L₁.map f).toFunctor.map
          ((liftFunctorOfFaithful π α V (SameBase V) (hFaithful V) (hLiftHom V)
            (objLift V) (objIso V) (hSameMap V)).map u) := by
  apply hFaithful V'
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    liftFunctorOfFaithful_map, liftNatCompOfFaithful_map, liftNatCompOfFaithful_map]
  have hπNat := (π.naturality f).inv.toNatTrans.naturality
    ((liftFunctorOfFaithful π α V (SameBase V) (hFaithful V) (hLiftHom V)
      (objLift V) (objIso V) (hSameMap V)).map u)
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hπNat
  dsimp only [liftFunctorOfFaithful, Functor.Faithful.div, Functor.copyObj, Iso.symm_inv,
    Iso.symm_hom] at hπNat ⊢
  simp only [Category.assoc]
  rw [← hπNat, (hLiftHom V _ _).2]
  have hαNat := (α.naturality f).hom.toNatTrans.naturality u
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hαNat
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((α.app V').toFunctor.map ((K.map f).toFunctor.map u)), hαNat]
  simp only [Category.assoc, ← (L₂.map f).toFunctor.map_comp_assoc, Iso.inv_hom_id_assoc]

/-- Lifted strong transformation `K ⟶ L₁`. -/
def liftStrongTransOfFaithful : K ⟶ L₁ where
  app V :=
    (liftFunctorOfFaithful π α V (SameBase V) (hFaithful V) (hLiftHom V)
      (objLift V) (objIso V) (hSameMap V)).toCatHom
  naturality {V V'} f := Cat.Hom.isoMk (NatIso.ofComponents
    (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
      hSameMap hSameNat f)
    (fun u => liftNatCompOfFaithful_natural π α SameBase hSymm hFaithful hLiftHom objLift objIso
      hSameMap hSameNat f u))
  naturality_naturality {V V'} f g η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.Hom₂.id_app,
      CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  naturality_id V := cat_strongTrans_nat_id_ext _ _ _ (fun x => by
    apply hFaithful V
    simp only [CategoryTheory.Functor.map_comp, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.ofComponents_hom_app, Functor.toCatHom_toFunctor]
    rw [liftNatCompOfFaithful_map, liftFunctorOfFaithful_map]
    dsimp only [liftFunctorOfFaithful, Functor.Faithful.div]
    have hπId := cat_strongTrans_nat_id_app π V (objLift V x)
    have hπId' : (π.app V).toFunctor.map ((L₁.mapId V).hom.toNatTrans.app (objLift V x)) =
        (π.naturality (𝟙 V)).hom.toNatTrans.app (objLift V x) ≫
          (L₂.mapId V).hom.toNatTrans.app ((π.app V).toFunctor.obj (objLift V x)) := hπId.symm
    rw [hπId']
    have hInvHom : (π.naturality (𝟙 V)).inv.toNatTrans.app (objLift V x) ≫
        (π.naturality (𝟙 V)).hom.toNatTrans.app (objLift V x) = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app (π.naturality (𝟙 V)) (objLift V x)
    simp only [Category.assoc]
    rw [← Category.assoc ((π.naturality (𝟙 V)).inv.toNatTrans.app (objLift V x)), hInvHom,
      Category.id_comp]
    have hL₂Nat := (L₂.mapId V).hom.toNatTrans.naturality (objIso V x).inv
    simp only [Cat.Hom.id_toFunctor, Functor.id_map] at hL₂Nat
    rw [hL₂Nat, ← Category.assoc ((α.naturality (𝟙 V)).hom.toNatTrans.app x),
      cat_strongTrans_nat_id_app α V x]
    rfl)
  naturality_comp {V₀ V₁ V₂} f g := cat_strongTrans_nat_comp_ext _ _ _ _ _ (fun x => by
    apply hFaithful V₂
    simp only [CategoryTheory.Functor.map_comp, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.ofComponents_hom_app, Functor.toCatHom_toFunctor]
    rw [liftNatCompOfFaithful_map, liftNatCompOfFaithful_map, liftFunctorOfFaithful_map]
    dsimp only [liftFunctorOfFaithful, Functor.Faithful.div]
    have hπPull : (π.app V₂).toFunctor.map
          ((L₁.map g).toFunctor.map
            (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
              hSameMap hSameNat f x).hom) =
        (π.naturality g).hom.toNatTrans.app (objLift V₁ ((K.map f).toFunctor.obj x)) ≫
          (L₂.map g).toFunctor.map ((π.app V₁).toFunctor.map
            (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
              hSameMap hSameNat f x).hom) ≫
          (π.naturality g).inv.toNatTrans.app ((L₁.map f).toFunctor.obj (objLift V₀ x)) := by
      have h1 := (π.naturality g).hom.toNatTrans.naturality
        (liftNatCompOfFaithful π α SameBase hSymm hFaithful hLiftHom objLift objIso
          hSameMap hSameNat f x).hom
      simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h1
      dsimp only [liftFunctorOfFaithful, Functor.Faithful.div] at h1
      have hInv := Cat.Hom.hom_inv_id_toNatTrans_app (π.naturality g)
        ((L₁.map f).toFunctor.obj (objLift V₀ x))
      have h2 := congrArg (· ≫ (π.naturality g).inv.toNatTrans.app
        ((L₁.map f).toFunctor.obj (objLift V₀ x))) h1
      rw [Category.assoc] at h2
      erw [hInv, Category.comp_id] at h2
      exact h2.trans (Category.assoc _ _ _)
    erw [hπPull, liftNatCompOfFaithful_map]
    have hπComp := cat_strongTrans_nat_comp_app π f g (objLift V₀ x)
    have hπComp' : (π.app V₂).toFunctor.map ((L₁.mapComp f g).hom.toNatTrans.app (objLift V₀ x)) =
        (π.naturality (f ≫ g)).hom.toNatTrans.app (objLift V₀ x) ≫
          (L₂.mapComp f g).hom.toNatTrans.app ((π.app V₀).toFunctor.obj (objLift V₀ x)) ≫
          (L₂.map g).toFunctor.map ((π.naturality f).inv.toNatTrans.app (objLift V₀ x)) ≫
          (π.naturality g).inv.toNatTrans.app ((L₁.map f).toFunctor.obj (objLift V₀ x)) := by
      have hInvG := Cat.Hom.hom_inv_id_toNatTrans_app (π.naturality g)
        ((L₁.map f).toFunctor.obj (objLift V₀ x))
      have hInvF := Cat.Hom.hom_inv_id_toNatTrans_app (π.naturality f) (objLift V₀ x)
      calc (π.app V₂).toFunctor.map ((L₁.mapComp f g).hom.toNatTrans.app (objLift V₀ x))
          = ((π.app V₂).toFunctor.map ((L₁.mapComp f g).hom.toNatTrans.app (objLift V₀ x)) ≫
            (π.naturality g).hom.toNatTrans.app ((L₁.map f).toFunctor.obj (objLift V₀ x)) ≫
            (L₂.map g).toFunctor.map ((π.naturality f).hom.toNatTrans.app (objLift V₀ x))) ≫
            (L₂.map g).toFunctor.map ((π.naturality f).inv.toNatTrans.app (objLift V₀ x)) ≫
            (π.naturality g).inv.toNatTrans.app ((L₁.map f).toFunctor.obj (objLift V₀ x)) := by
              simp only [Category.assoc]
              rw [← (L₂.map g).toFunctor.map_comp_assoc, hInvF]
              erw [CategoryTheory.Functor.map_id, Category.id_comp, hInvG, Category.comp_id]
        _ = ((π.naturality (f ≫ g)).hom.toNatTrans.app (objLift V₀ x) ≫
            (L₂.mapComp f g).hom.toNatTrans.app ((π.app V₀).toFunctor.obj (objLift V₀ x))) ≫
            (L₂.map g).toFunctor.map ((π.naturality f).inv.toNatTrans.app (objLift V₀ x)) ≫
            (π.naturality g).inv.toNatTrans.app ((L₁.map f).toFunctor.obj (objLift V₀ x)) := by
              rw [← hπComp]
        _ = _ := Category.assoc _ _ _
    rw [hπComp']
    have hInvFG := Cat.Hom.inv_hom_id_toNatTrans_app (π.naturality (f ≫ g)) (objLift V₀ x)
    have hInvG2 := Cat.Hom.inv_hom_id_toNatTrans_app (π.naturality g)
      (objLift V₁ ((K.map f).toFunctor.obj x))
    simp only [Category.assoc]
    rw [← Category.assoc ((π.naturality (f ≫ g)).inv.toNatTrans.app (objLift V₀ x)), hInvFG,
      Category.id_comp]
    rw [← Category.assoc ((π.naturality g).inv.toNatTrans.app _), hInvG2, Category.id_comp]
    have hL₂CompNat := (L₂.mapComp f g).hom.toNatTrans.naturality (objIso V₀ x).inv
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hL₂CompNat
    rw [← Category.assoc ((L₂.map (f ≫ g)).toFunctor.map (objIso V₀ x).inv), hL₂CompNat]
    simp only [Category.assoc]
    rw [← Category.assoc ((α.naturality (f ≫ g)).hom.toNatTrans.app x),
      cat_strongTrans_nat_comp_app α f g x]
    simp only [Category.assoc, Cat.Hom.comp_toFunctor, Functor.comp_obj,
      Iso.inv_hom_id_assoc, ← (L₂.map g).toFunctor.map_comp_assoc]
    erw [← (L₂.map g).toFunctor.map_comp_assoc, Iso.inv_hom_id_assoc]
    rfl)


end AbstractLift

/-! ### Slice-extension base change along `r : W ⟶ T` -/



section SlicePullback




end SlicePullback

/-! ### Base change on the affine-line action domain -/


end HodgeAtoms.Stack
