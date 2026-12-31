module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

private theorem totalStackCompUnitApp {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    (e : Fibre(S₀))
    (d : Pseudofunctor.CoGrothendieck.domainCartesianLift e.base (h ≫ g) ⟶
      { base := S₀, fiber := e.base }) :
    (P.mapComp d.op.toLoc
      (𝟙 (LocallyDiscrete.mk (op ((ι X S₂).obj
        ((X.map (h ≫ g).op.toLoc).toFunctor.obj e.base)))))).hom.toNatTrans.app e.fiber =
      (P.map₂ (ρ_ d.op.toLoc).hom).toNatTrans.app e.fiber ≫
        (P.mapId (LocallyDiscrete.mk (op ((ι X S₂).obj
          ((X.map (h ≫ g).op.toLoc).toFunctor.obj e.base))))).inv.toNatTrans.app
            ((P.map d.op.toLoc).toFunctor.obj e.fiber) := by
  convert P.mapComp_id_right_hom_app d.op.toLoc e.fiber using 1
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward composition comparison followed by its inverse is the identity. -/
@[blueprint "total_stack_comparison_comp_hom_inv"]
theorem totalStack_comparison_comp_hom_inv :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    (e : Fibre(S₀)), totalStackMapCompHom P g h e ≫ totalStackMapCompInv P g h e = 𝟙 _ := by
  intro S₂ S₁ S₀ g h e
  let u := Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)
  let m := (ι X S₂).map (u.hom.app e.base)
  let n := (ι X S₂).map (u.inv.app e.base)
  have hbase : m ≫ n = 𝟙 _ := by
    dsimp [m, n, u]
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact (ι X S₂).map_id _
  have hbaseInv : n ≫ m = 𝟙 _ := by
    dsimp [m, n, u]
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact (ι X S₂).map_id _
  have hcart : n ≫ cartesianLift (F := X) e.base (h ≫ g) =
      cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
        cartesianLift (F := X) e.base g := by
    rw [cart_comp g h e.base]
    calc
      n ≫ (m ≫ cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
          cartesianLift (F := X) e.base g) =
          (n ≫ m) ≫ cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
            cartesianLift (F := X) e.base g := by simp [Category.assoc]
      _ = cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
          cartesianLift (F := X) e.base g := by simp [hbaseInv]
  rw [totalStackMapCompHom_eq, totalStackMapCompInv_eq P g h e hcart]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Iso.hom_inv_id_app _ _) ?_
  · have hQmapComp : ∀ {S : C} {x y z : X.obj ⟨op S⟩} (a : x ⟶ y) (b : y ⟶ z)
        (p : P.obj ⟨op ⟨S, z⟩⟩),
        ((((ι X S).op.toPseudofunctor.comp P).mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans.app p) =
          (pbComp ((ι X S).map a) ((ι X S).map b) p).inv ≫
            pbEq (Functor.map_comp (ι X S) a b).symm p := by
      intro S x y z a b p
      rw [Pseudofunctor.comp_mapComp]
      simp only [Iso.trans_inv, Cat.Hom₂.comp_app]
      change (pbComp ((ι X S).map a) ((ι X S).map b) p).inv ≫
        (P.map₂ (((ι X S).op.toPseudofunctor.mapComp b.op.toLoc a.op.toLoc).inv)).toNatTrans.app p = _
      congr 1
      have hmap : ((ι X S).op.toPseudofunctor.mapComp b.op.toLoc a.op.toLoc).inv =
          eqToHom (by
            change ((ι X S).map a ≫ (ι X S).map b).op.toLoc = ((ι X S).map (a ≫ b)).op.toLoc
            rw [Functor.map_comp]) := by
        apply Subsingleton.elim
      rw [hmap, PrelaxFunctor.map₂_eqToHom]
      simp [pbEq]
    have hpbHom : ∀ {a b c : Pseudofunctor.CoGrothendieck X} (f : a ⟶ b)
        (k : b ⟶ c) (p : P.obj ⟨op c⟩),
        (P.mapComp k.op.toLoc f.op.toLoc).hom.toNatTrans.app p = (pbComp f k p).hom := by
      intro a b c f k p
      rfl
    have hpbInv : ∀ {a b c : Pseudofunctor.CoGrothendieck X} (f : a ⟶ b)
        (k : b ⟶ c) (p : P.obj ⟨op c⟩),
        (P.mapComp k.op.toLoc f.op.toLoc).inv.toNatTrans.app p = (pbComp f k p).inv := by
      intro a b c f k p
      rfl
    have hQmap : ∀ {x y : X.obj ⟨op S₂⟩} (f : x ⟶ y),
        (((ι X S₂).op.toPseudofunctor.comp P).map f.op.toLoc).toFunctor =
          (P.map ((ι X S₂).map f).op.toLoc).toFunctor := by
      intro x y f
      rfl
    have hTBase : ∀ {T S : C} (f : T ⟶ S) (z : Fibre(S)),
        ((totalStackMap P f).obj z).base =
          (X.map f.op.toLoc).toFunctor.obj z.base := by
      intro T S f z
      rfl
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
    rw [hQmapComp]
    let a := cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h
    let b := cartesianLift (F := X) e.base g
    let c := a ≫ b
    let d := cartesianLift (F := X) e.base (h ≫ g)
    let z := (totalStackMap P (h ≫ g)).obj e
    let pz := (P.map d.op.toLoc).toFunctor.obj e.fiber
    change
      (pbEq (cart_comp g h e.base) e.fiber ≫ (pbComp m c e.fiber).hom ≫
        (P.map m.op.toLoc).toFunctor.map (pbComp a b e.fiber).hom) ≫
        (P.map m.op.toLoc).toFunctor.map
          ((pbComp a b e.fiber).inv ≫
            pbEq hcart.symm e.fiber ≫ (pbComp n d e.fiber).hom) ≫
        (pbComp m n pz).inv ≫ pbEq (Functor.map_comp (ι X S₂) _ _).symm pz =
      (((ι X S₂).op.toPseudofunctor.comp P).mapId ⟨op z.base⟩).inv.toNatTrans.app pz ≫
        eqToHom _
    have hcancel :
        (P.map m.op.toLoc).toFunctor.map (pbComp a b e.fiber).hom ≫
          (P.map m.op.toLoc).toFunctor.map (pbComp a b e.fiber).inv = 𝟙 _ := by
      rw [← Functor.map_comp]
      simp
    simp only [Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hcancel]
    have hpbEq_right_hom : ∀ {u₀ u₁ u₂ : X.CoGrothendieck} (α : u₀ ⟶ u₁)
        {β β' : u₁ ⟶ u₂} (hβ : β = β') (p : P.obj ⟨op u₂⟩),
        (pbComp α β p).hom ≫ (P.map α.op.toLoc).toFunctor.map (pbEq hβ p) =
          pbEq (congrArg (α ≫ ·) hβ) p ≫ (pbComp α β' p).hom := by
      intro u₀ u₁ u₂ α β β' hβ p
      subst hβ
      simp [pbEq]
    have hpbComp_assoc : ∀ {u₀ u₁ u₂ u₃ : X.CoGrothendieck}
        (α : u₀ ⟶ u₁) (β : u₁ ⟶ u₂) (γ : u₂ ⟶ u₃) (p : P.obj ⟨op u₃⟩),
        (pbComp α β ((P.map γ.op.toLoc).toFunctor.obj p)).inv ≫
            (pbComp (α ≫ β) γ p).inv =
          (P.map α.op.toLoc).toFunctor.map (pbComp β γ p).inv ≫
            (pbComp α (β ≫ γ) p).inv ≫ pbEq (Category.assoc α β γ).symm p := by
      intro u₀ u₁ u₂ u₃ α β γ p
      have h := P.mapComp_assoc_right_inv_app γ.op.toLoc β.op.toLoc α.op.toLoc p
      have hass :
          (P.map₂ (α_ γ.op.toLoc β.op.toLoc α.op.toLoc).hom).toNatTrans.app p =
            pbEq (Category.assoc α β γ).symm p := by
        rw [Strict.associator_eqToIso]
        simp [PrelaxFunctor.map₂_eqToHom, pbEq]
      erw [hass] at h
      exact h
    have hpbComp_hom_assoc : ∀ {u₀ u₁ u₂ u₃ : X.CoGrothendieck}
        (α : u₀ ⟶ u₁) (β : u₁ ⟶ u₂) (γ : u₂ ⟶ u₃) (p : P.obj ⟨op u₃⟩),
        (P.map α.op.toLoc).toFunctor.map (pbComp β γ p).hom ≫
            (pbComp α β ((P.map γ.op.toLoc).toFunctor.obj p)).inv ≫
            (pbComp (α ≫ β) γ p).inv =
          (pbComp α (β ≫ γ) p).inv ≫ pbEq (Category.assoc α β γ).symm p := by
      intro u₀ u₁ u₂ u₃ α β γ p
      rw [hpbComp_assoc α β γ p, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hAssocSegment :
        (P.map m.op.toLoc).toFunctor.map (pbComp n d e.fiber).hom ≫
          (pbComp m n pz).inv =
        (pbComp m (n ≫ d) e.fiber).inv ≫
          pbEq (Category.assoc m n d).symm e.fiber ≫
            (pbComp (m ≫ n) d e.fiber).hom := by
      apply (cancel_mono (pbComp (m ≫ n) d e.fiber).inv).mp
      calc
        ((P.map m.op.toLoc).toFunctor.map (pbComp n d e.fiber).hom ≫
            (pbComp m n pz).inv) ≫ (pbComp (m ≫ n) d e.fiber).inv =
          (pbComp m (n ≫ d) e.fiber).inv ≫
            pbEq (Category.assoc m n d).symm e.fiber := by
              calc
                ((P.map m.op.toLoc).toFunctor.map (pbComp n d e.fiber).hom ≫
                    (pbComp m n pz).inv) ≫ (pbComp (m ≫ n) d e.fiber).inv =
                  (P.map m.op.toLoc).toFunctor.map (pbComp n d e.fiber).hom ≫
                    (pbComp m n pz).inv ≫ (pbComp (m ≫ n) d e.fiber).inv :=
                      Category.assoc _ _ _
                _ = (pbComp m (n ≫ d) e.fiber).inv ≫
                    pbEq (Category.assoc m n d).symm e.fiber := by
                      dsimp only [pz]
                      exact hpbComp_hom_assoc m n d e.fiber
        _ = ((pbComp m (n ≫ d) e.fiber).inv ≫
            pbEq (Category.assoc m n d).symm e.fiber ≫
              (pbComp (m ≫ n) d e.fiber).hom) ≫
            (pbComp (m ≫ n) d e.fiber).inv := by
              simp [Category.assoc]
    rw [reassoc_of% (hpbEq_right_hom m hcart.symm e.fiber)]
    rw [reassoc_of% hAssocSegment]
    have hEq : d = m ≫ (n ≫ d) := by
      calc
        d = m ≫ c := by simpa [d, c, m, a, b, u] using cart_comp g h e.base
        _ = m ≫ (n ≫ d) := congrArg (m ≫ ·) hcart.symm
    have hEqMerge :
        pbEq (cart_comp g h e.base) e.fiber ≫
          pbEq (congrArg (m ≫ ·) hcart.symm) e.fiber = pbEq hEq e.fiber := by
      simp [pbEq]
    rw [reassoc_of% hEqMerge]
    simp only [d]
    rw [Iso.hom_inv_id_assoc]
    have hEq2 : d = (m ≫ n) ≫ d := by
      calc
        d = m ≫ (n ≫ d) := hEq
        _ = (m ≫ n) ≫ d := (Category.assoc m n d).symm
    have hEqMerge2 :
        pbEq hEq e.fiber ≫ pbEq (Category.assoc m n d).symm e.fiber = pbEq hEq2 e.fiber := by
      simp [pbEq]
    rw [reassoc_of% hEqMerge2]
    have hnmOp : n.op.toLoc ≫ m.op.toLoc = 𝟙 _ := by
      calc
        n.op.toLoc ≫ m.op.toLoc = (n.op ≫ m.op).toLoc := by rw [Quiver.Hom.comp_toLoc]
        _ = (m ≫ n).op.toLoc := by rw [← op_comp]
        _ = (𝟙 _).op.toLoc := congrArg (fun f => f.op.toLoc) hbase
        _ = 𝟙 _ := by simp
    have hEq2op : d.op.toLoc = ((m ≫ n) ≫ d).op.toLoc :=
      congrArg (fun f => f.op.toLoc) hEq2
    have hEq2Cell :
        eqToHom hEq2op = (ρ_ d.op.toLoc).inv ≫ (d.op.toLoc ◁ eqToHom hnmOp.symm) := by
      apply Subsingleton.elim
    have hmapEq := congrArg P.map₂ hEq2Cell
    have hmapEqApp := congrArg (fun α => α.toNatTrans.app e.fiber) hmapEq
    have hpbEq : pbEq hEq2 e.fiber = (P.map₂ (eqToHom hEq2op)).toNatTrans.app e.fiber := by
      simp [pbEq, PrelaxFunctor.map₂_eqToHom]
    have hcohSymm := P.map₂_whisker_left d.op.toLoc (eqToHom hnmOp.symm)
    have hcohSymmApp := congrArg (fun α => α.toNatTrans.app e.fiber) hcohSymm
    simp only [PrelaxFunctor.map₂_comp, Cat.Hom₂.comp_app] at hmapEqApp
    rw [hpbEq, hmapEqApp]
    rw [← hpbHom (m ≫ n) d e.fiber]
    simp only [op_comp, Quiver.Hom.comp_toLoc]
    rw [hcohSymmApp]
    simp only [Cat.Hom₂.comp_app, Iso.hom_inv_id_app]
    simp only [← Quiver.Hom.comp_toLoc, ← op_comp]
    have hρcancel :
        (P.map₂ (ρ_ d.op.toLoc).inv).toNatTrans.app e.fiber ≫
          (P.map₂ (ρ_ d.op.toLoc).hom).toNatTrans.app e.fiber = 𝟙 _ := by
      simpa using congrArg (fun α => α.toNatTrans.app e.fiber)
        (P.map₂_inv_hom (ρ_ d.op.toLoc))
    have hcompCancel :
        (P.mapComp d.op.toLoc (m ≫ n).op.toLoc).inv.toNatTrans.app e.fiber ≫
          (P.mapComp d.op.toLoc (m ≫ n).op.toLoc).hom.toNatTrans.app e.fiber = 𝟙 _ := by
      simpa using congrArg (fun α => α.toNatTrans.app e.fiber)
        (Iso.inv_hom_id (P.mapComp d.op.toLoc (m ≫ n).op.toLoc))
    rw [totalStackCompUnitApp (P := P) g h e d]
    simp only [← Category.assoc, hρcancel, Category.id_comp]
    simp only [Category.assoc, hcompCancel, Category.id_comp]
    simp only [Pseudofunctor.comp_mapId, Iso.trans_inv, Cat.Hom₂.comp_app]
    have hMapId :
        (P.mapId { as := op ((ι X S₂).obj ((X.map (h ≫ g).op.toLoc).toFunctor.obj e.base)) }).inv.toNatTrans.app
            ((P.map d.op.toLoc).toFunctor.obj e.fiber) =
          (P.mapId ((ι X S₂).op.toPseudofunctor.obj { as := op z.base })).inv.toNatTrans.app pz := by
      rfl
    rw [hMapId]
    simp only [Category.assoc]
    simp [pbEq, PrelaxFunctor.map₂Iso, PrelaxFunctor.map₂_eqToHom]

end HodgeAtoms.Stack
