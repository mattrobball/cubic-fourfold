module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u vP uP

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_map_id"]
theorem totalStack_map_id :
    (∀ {S' S : C} (g : S' ⟶ S) (e : Fibre(S)), totalStackMapHom P g (𝟙 e) = 𝟙 (totalStackMapObj P g e)) := by
  intro S' S g e
  have hbase :
      (totalStackMapHom P g (𝟙 e)).base =
        ((𝟙 (totalStackMapObj P g e) : totalStackMapObj P g e ⟶ totalStackMapObj P g e)).base := by
    show (X.map g.op.toLoc).toFunctor.map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  have hfiber :
      (totalStackMapHom P g (𝟙 e)).fiber =
        ((𝟙 (totalStackMapObj P g e) : totalStackMapObj P g e ⟶ totalStackMapObj P g e)).fiber ≫
          eqToHom (hbase ▸ rfl) := by
    let J_obj : ∀ (T : C), Fibre(T) → P.CoGrothendieck :=
      fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
    let J_hom : ∀ {T : C} {e e' : Fibre(T)}, (e ⟶ e') → (J_obj T e ⟶ J_obj T e') :=
      fun q => ⟨(ι X _).map q.base, q.fiber⟩
    let L_P (g : S' ⟶ S) (e : Fibre(S)) :
        J_obj S' ((totalStackMapObj P g) e) ⟶ J_obj S e :=
      cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
    have J_id : ∀ {T : C} (f : Fibre(T)), J_hom (𝟙 f) = 𝟙 (J_obj T f) := by
      intro T f
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · show (ι X T).map (𝟙 f.base) = 𝟙 _
        exact CategoryTheory.Functor.map_id _ _
      · change Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 f) =
          (P.mapId ⟨op ((ι X T).obj f.base)⟩).inv.toNatTrans.app f.fiber ≫ eqToHom _
        simp [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, Pseudofunctor.comp_mapId,
          PrelaxFunctor.map₂_eqToHom]
        rfl
    have J_mapHom : ∀ {e e' : Fibre(S)} (q : e ⟶ e'),
        J_hom (totalStackMapHom P g q) ≫ L_P g e' = L_P g e ≫ J_hom q := by
      intro e e' q
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
        (cartesianLift_comp_ι_map g q.base).symm ?_
      let p : P.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
      let p' : P.obj ⟨op ⟨S, e'.base⟩⟩ := e'.fiber
      let qf : p ⟶ (P.map ((ι X S).map q.base).op.toLoc).toFunctor.obj p' := q.fiber
      change ((P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
          (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) p').inv ≫
          pbEq (cartesianLift_comp_ι_map g q.base) p' ≫
          (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
            (cartesianLift (F := X) e'.base g) p').hom) ≫
          (P.map ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base)).op.toLoc).toFunctor.map (𝟙 _) ≫
          (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
            (cartesianLift (F := X) e'.base g) p').inv =
        (𝟙 _ ≫ (P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
          (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) p').inv) ≫ eqToHom _
      rw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, ← Category.assoc]
    have cancel_L_P : ∀ {a : Fibre(S')} {α β : a ⟶ totalStackMapObj P g e},
        J_hom α ≫ L_P g e = J_hom β ≫ L_P g e → α = β := by
      intro a α β h
      have hbase' : α.base = β.base := by
        have hx : (ι X S').map α.base ≫ cartesianLift (F := X) e.base g =
            (ι X S').map β.base ≫ cartesianLift (F := X) e.base g :=
          congrArg Pseudofunctor.CoGrothendieck.Hom.base h
        have hxf := Pseudofunctor.CoGrothendieck.Hom.congr hx
        change (α.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv) ≫
            (X.map (𝟙 S').op.toLoc).toFunctor.map (𝟙 _) ≫
            ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e.base).inv =
          ((β.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv) ≫
            (X.map (𝟙 S').op.toLoc).toFunctor.map (𝟙 _) ≫
            ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e.base).inv) ≫
            eqToHom rfl at hxf
        rw [CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id] at hxf
        erw [Category.id_comp] at hxf
        exact (cancel_mono (((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv)).mp
          ((cancel_mono (((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e.base).inv)).mp hxf)
      cases α with | mk αb αf =>
      cases β with | mk βb βf =>
      dsimp at hbase'
      subst hbase'
      have hpf := Pseudofunctor.CoGrothendieck.Hom.congr h
      let p : P.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
      let a0 : P.obj ⟨op ((ι X S').obj a.base)⟩ := a.fiber
      let αf' : a0 ⟶ (P.map ((ι X S').map αb).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.obj p) := αf
      let βf' : a0 ⟶ (P.map ((ι X S').map αb).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.obj p) := βf
      change αf' ≫ (P.map ((ι X S').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
          (pbComp ((ι X S').map αb) (cartesianLift (F := X) e.base g) p).inv =
        (βf' ≫ (P.map ((ι X S').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
          (pbComp ((ι X S').map αb) (cartesianLift (F := X) e.base g) p).inv) ≫
          eqToHom rfl at hpf
      erw [CategoryTheory.Functor.map_id, Category.id_comp] at hpf
      rw [eqToHom_refl, Category.comp_id] at hpf
      have hfeq : αf' = βf' :=
        (cancel_mono (pbComp ((ι X S').map αb) (cartesianLift (F := X) e.base g) p).inv).mp hpf
      exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk αb) hfeq
    have hJ : J_hom (totalStackMapHom P g (𝟙 e)) ≫ L_P g e =
        J_hom (𝟙 (totalStackMapObj P g e)) ≫ L_P g e := by
      calc J_hom (totalStackMapHom P g (𝟙 e)) ≫ L_P g e
          = L_P g e ≫ J_hom (𝟙 e) := J_mapHom (𝟙 e)
        _ = L_P g e ≫ 𝟙 (J_obj S e) := by rw [J_id e]
        _ = L_P g e := Category.comp_id _
        _ = 𝟙 (J_obj S' ((totalStackMapObj P g) e)) ≫ L_P g e := (Category.id_comp _).symm
        _ = J_hom (𝟙 (totalStackMapObj P g e)) ≫ L_P g e := by rw [← J_id ((totalStackMapObj P g) e)]
    have hEq := cancel_L_P hJ
    have hfiber' := Pseudofunctor.CoGrothendieck.Hom.congr hEq
    change (totalStackMapHom P g (𝟙 e)).fiber =
      ((𝟙 (totalStackMapObj P g e) : totalStackMapObj P g e ⟶ totalStackMapObj P g e)).fiber ≫
        eqToHom (hbase ▸ rfl) at hfiber'
    exact hfiber'
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
  exact hfiber

end HodgeAtoms.Stack
