module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdHom
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapIdInv

public section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

set_option backward.isDefEq.respectTransparency false in
/-- For the named inverse and forward identity comparisons, if `h` identifies the base component
of their composite with that of the identity, the fibre component of the composite is the identity
fibre component followed by transport along `h`. -/
@[blueprint "total_stack_comparison_id_inv_hom_fiber"]
theorem totalStack_comparison_id_inv_hom_fiber {S : C} (e : Fibre(S))
    (h : (totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e).base =
      (𝟙 e : e ⟶ e).base) :
    (totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e).fiber =
      (𝟙 e : e ⟶ e).fiber ≫ eqToHom (h ▸ rfl) := by
  have hbase : (totalStackMapIdInv P S e ≫ totalStackMapIdHom P S e).base =
      (𝟙 e : e ⟶ e).base := by
    change (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base ≫
        (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).hom.app e.base = 𝟙 e.base
    exact CategoryTheory.Iso.inv_hom_id_app (Cat.Hom.toNatIso (X.mapId ⟨op S⟩)) e.base
  have hpbEq_right_hom : ∀ {u₀ u₁ u₂ : X.CoGrothendieck} (α : u₀ ⟶ u₁)
      {β β' : u₁ ⟶ u₂} (hβ : β = β') (p : P.obj ⟨op u₂⟩),
      (pbComp α β p).hom ≫ (P.map α.op.toLoc).toFunctor.map (pbEq hβ p) =
        pbEq (congrArg (α ≫ ·) hβ) p ≫ (pbComp α β' p).hom := by
    intro u₀ u₁ u₂ α β β' hβ p
    subst hβ
    simp [pbEq]
  have hQmap : ∀ {x y : X.obj ⟨op S⟩} (f : x ⟶ y),
      (((ι X S).op.toPseudofunctor.comp P).map f.op.toLoc).toFunctor =
        (P.map ((ι X S).map f).op.toLoc).toFunctor := by
    intro x y f
    rfl
  have hQmapComp : ∀ {x y z : X.obj ⟨op S⟩} (a : x ⟶ y) (b : y ⟶ z)
      (p : P.obj ⟨op ⟨S, z⟩⟩),
      (((ι X S).op.toPseudofunctor.comp P).mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans.app p =
        (pbComp ((ι X S).map a) ((ι X S).map b) p).inv ≫
          pbEq (Functor.map_comp (ι X S) a b).symm p := by
    intro x y z a b p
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
  let α := (ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base)
  let β := cartesianLift (F := X) e.base (𝟙 S)
  let β' := (ι X S).map ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).hom.app e.base)
  have hβ : β = β' := cart_id S e.base
  have hmap :
      (((ι X S).op.toPseudofunctor.comp P).map
        ((Cat.Hom.toNatIso (X.mapId ⟨op S⟩)).inv.app e.base).op.toLoc).toFunctor.map
          (pbEq hβ e.fiber) =
        (P.map α.op.toLoc).toFunctor.map (pbEq hβ e.fiber) := by
    rfl
  have hcancel : (pbComp α β e.fiber).hom ≫
      (P.map α.op.toLoc).toFunctor.map (pbEq hβ e.fiber) ≫
      (pbComp α β' e.fiber).inv = pbEq (congrArg (α ≫ ·) hβ) e.fiber := by
    calc
      (pbComp α β e.fiber).hom ≫
            (P.map α.op.toLoc).toFunctor.map (pbEq hβ e.fiber) ≫
            (pbComp α β' e.fiber).inv =
          ((pbComp α β e.fiber).hom ≫
            (P.map α.op.toLoc).toFunctor.map (pbEq hβ e.fiber)) ≫
            (pbComp α β' e.fiber).inv := by simp only [Category.assoc]
      _ = (pbEq (congrArg (α ≫ ·) hβ) e.fiber ≫
            (pbComp α β' e.fiber).hom) ≫ (pbComp α β' e.fiber).inv := by
          rw [hpbEq_right_hom α hβ e.fiber]
      _ = pbEq (congrArg (α ≫ ·) hβ) e.fiber := by simp [Category.assoc]
  have hpbCompCancel :
      (pbComp α β' e.fiber).hom ≫ (pbComp α β' e.fiber).inv = 𝟙 _ := by
    exact (Cat.Hom.toNatIso (P.mapComp β'.op.toLoc α.op.toLoc)).hom_inv_id_app e.fiber
  rw [Subsingleton.elim h hbase]
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
    totalStackMapIdInv, totalStackMapIdHom]
  simp only [hQmapComp]
  rw [hmap]
  simp only [Category.assoc]
  rw [reassoc_of% (hpbEq_right_hom α hβ e.fiber)]
  rw [reassoc_of% hpbCompCancel]
  simp only [pbId, Pseudofunctor.comp_mapId, Iso.trans_inv, Cat.Hom₂.comp_app]
  have hMapId :
      ((Cat.Hom.toNatIso (P.mapId { as := op ((ι X S).obj e.base) })).app e.fiber).inv =
        (P.mapId ((ι X S).op.toPseudofunctor.obj { as := op e.base })).inv.toNatTrans.app
          e.fiber := by
    rfl
  rw [hMapId]
  simp only [Category.assoc]
  simp [pbEq, PrelaxFunctor.map₂Iso, PrelaxFunctor.map₂_eqToHom]

end HodgeAtoms.Stack
