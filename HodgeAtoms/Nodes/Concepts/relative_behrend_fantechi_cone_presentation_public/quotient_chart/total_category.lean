module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Groupoid
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Vertical maps in the total category of a pseudofunctor -/

public section

universe v u v' u'

open CategoryTheory Bicategory Opposite Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

set_option backward.isDefEq.respectTransparency false in
/-- The functor on total categories induced by `α` sends the vertical map of `φ` to the vertical map
of `α φ`. -/
theorem total_map_vertical (α : F ⟶ G) (S : C) {x y : F.obj ⟨op S⟩} (φ : x ⟶ y) :
    (CoGrothendieck.map α).map ((CoGrothendieck.ι F S).map φ) =
      (CoGrothendieck.ι G S).map ((α.app ⟨op S⟩).toFunctor.map φ) := by
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  change (α.app ⟨op S⟩).toFunctor.map (φ ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app y) ≫
      (α.naturality (𝟙 (⟨op S⟩ : LocallyDiscrete Cᵒᵖ))).hom.toNatTrans.app y =
    ((α.app ⟨op S⟩).toFunctor.map φ ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app
      ((α.app ⟨op S⟩).toFunctor.obj y)) ≫ 𝟙 _
  rw [Category.comp_id, Functor.map_comp, Category.assoc]
  congr 1
  simp [StrongTrans.naturality_id_hom_app, Cat.Hom.id_toFunctor, ← Functor.map_comp_assoc,
    ← Cat.Hom₂.comp_app]

set_option backward.isDefEq.respectTransparency false in
/-- If the fibres of `F` are groupoids, a map in the total category with the same base as `A`
factors through `A` by a unique vertical map. -/
theorem existsUnique_vertical_comp [∀ X, IsGroupoid (F.obj X)] {S : C} {x y : F.obj ⟨op S⟩}
    {z : CoGrothendieck F} (A : (CoGrothendieck.ι F S).obj y ⟶ z)
    (p : (CoGrothendieck.ι F S).obj x ⟶ z) (h : p.base = A.base) :
    ∃! φ : x ⟶ y, (CoGrothendieck.ι F S).map φ ≫ A = p := by
  obtain ⟨b, a⟩ := A
  obtain ⟨b', w⟩ := p
  obtain rfl : b' = b := h
  let K : y ⟶ (F.map (𝟙 S ≫ b').op.toLoc).toFunctor.obj z.fiber :=
    (F.mapId ⟨op S⟩).inv.toNatTrans.app y ≫ (F.map (𝟙 S).op.toLoc).toFunctor.map a ≫
      (F.mapComp b'.op.toLoc (𝟙 S).op.toLoc).inv.toNatTrans.app z.fiber
  have hb : b' = 𝟙 S ≫ b' := (Category.id_comp b').symm
  let e : (F.map b'.op.toLoc).toFunctor.obj z.fiber ⟶
      (F.map (𝟙 S ≫ b').op.toLoc).toFunctor.obj z.fiber := eqToHom (by rw [← hb])
  have hK : ∀ φ : x ⟶ y, ((CoGrothendieck.ι F S).map φ ≫
      (⟨b', a⟩ : (CoGrothendieck.ι F S).obj y ⟶ z)).fiber = φ ≫ K := fun φ => by
    simp [K]
    rfl
  have hiff : ∀ φ : x ⟶ y, (CoGrothendieck.ι F S).map φ ≫
      (⟨b', a⟩ : (CoGrothendieck.ι F S).obj y ⟶ z) = ⟨b', w⟩ ↔ φ ≫ K = w ≫ e := fun φ => by
    rw [CoGrothendieck.Hom.ext_iff, hK]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hb.symm, h⟩⟩
  refine ⟨(w ≫ e) ≫ inv K, (hiff _).mpr (by simp), fun φ hφ => ?_⟩
  rw [← (hiff φ).mp hφ]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Composing a map of the total category with a vertical map changes only the fibre component. -/
theorem comp_total_vertical {S : C} {x : CoGrothendieck G} {y z : G.obj ⟨op S⟩}
    (b : x.base ⟶ S) (w : x.fiber ⟶ (G.map b.op.toLoc).toFunctor.obj y) (m : y ⟶ z) :
    (⟨b, w⟩ : x ⟶ (CoGrothendieck.ι G S).obj y) ≫ (CoGrothendieck.ι G S).map m =
      ⟨b, w ≫ (G.map b.op.toLoc).toFunctor.map m⟩ := by
  let k : x ⟶ (CoGrothendieck.ι G S).obj z := ⟨b, w ≫ (G.map b.op.toLoc).toFunctor.map m⟩
  have hk : k ≫ 𝟙 _ = k := Category.comp_id k
  refine Eq.trans ?_ hk
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  change w ≫ (G.map b.op.toLoc).toFunctor.map (m ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app z) ≫ _ =
    ((w ≫ (G.map b.op.toLoc).toFunctor.map m) ≫ (G.map b.op.toLoc).toFunctor.map
      ((G.mapId ⟨op S⟩).inv.toNatTrans.app z) ≫ _) ≫ 𝟙 _
  rw [Category.comp_id, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composing a vertical map with a map of the total category changes only the fibre component. -/
theorem total_vertical_comp {S : C} {x y : G.obj ⟨op S⟩} {z : CoGrothendieck G}
    (m : x ⟶ y) (b : S ⟶ z.base) (w : y ⟶ (G.map b.op.toLoc).toFunctor.obj z.fiber) :
    (CoGrothendieck.ι G S).map m ≫ (⟨b, w⟩ : (CoGrothendieck.ι G S).obj y ⟶ z) =
      ⟨b, m ≫ w⟩ := by
  let k : (CoGrothendieck.ι G S).obj x ⟶ z := ⟨b, m ≫ w⟩
  have hk : 𝟙 _ ≫ k = k := Category.id_comp k
  refine Eq.trans ?_ hk
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  change (m ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app y) ≫
      (G.map (𝟙 (⟨op S⟩ : LocallyDiscrete Cᵒᵖ))).toFunctor.map w ≫ _ =
    ((G.mapId ⟨op S⟩).inv.toNatTrans.app x ≫
      (G.map (𝟙 (⟨op S⟩ : LocallyDiscrete Cᵒᵖ))).toFunctor.map (m ≫ w) ≫ _) ≫ 𝟙 _
  have h := (G.mapId ⟨op S⟩).inv.toNatTrans.naturality m
  have h' : m ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app y =
      (G.mapId ⟨op S⟩).inv.toNatTrans.app x ≫
        (G.map (𝟙 (⟨op S⟩ : LocallyDiscrete Cᵒᵖ))).toFunctor.map m := h
  rw [Category.comp_id, Functor.map_comp, h', Category.assoc, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A modification between `α` and `β` gives a natural transformation between the induced functors
on total categories, whose components are vertical. -/
theorem exists_total_natTrans {α β : F ⟶ G} (m : α ⟶ β) :
    ∃ σ : CoGrothendieck.map α ⟶ CoGrothendieck.map β, ∀ x : CoGrothendieck F,
      σ.app x = (CoGrothendieck.ι G x.base).map
        ((m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) := by
  refine ⟨{ app := fun x => (CoGrothendieck.ι G x.base).map
              ((m.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
            naturality := fun x y f => ?_ }, fun _ => rfl⟩
  have hnat : (m.as.app ⟨op x.base⟩).toNatTrans.app
        ((F.map f.base.op.toLoc).toFunctor.obj y.fiber) ≫
          (β.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber =
      (α.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber ≫
        (G.map f.base.op.toLoc).toFunctor.map ((m.as.app ⟨op y.base⟩).toNatTrans.app y.fiber) :=
    congrArg (fun k => k.toNatTrans.app y.fiber) (m.as.naturality f.base.op.toLoc)
  have hv := (m.as.app ⟨op x.base⟩).toNatTrans.naturality f.fiber
  refine (comp_total_vertical (x := (CoGrothendieck.map α).obj x) f.base _ _).trans
    (Eq.trans ?_ (total_vertical_comp (z := (CoGrothendieck.map β).obj y) _ f.base _).symm)
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((α.app ⟨op x.base⟩).toFunctor.map f.fiber ≫ ·) hnat.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (β.naturality f.base.op.toLoc).hom.toNatTrans.app y.fiber) hv).trans ?_
  exact Category.assoc _ _ _

end HodgeAtoms.Stack
