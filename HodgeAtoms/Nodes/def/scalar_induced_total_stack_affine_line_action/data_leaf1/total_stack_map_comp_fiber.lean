module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_map_comp_base

public section

open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u vP uP

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_map_comp_fiber"]
theorem totalStack_map_comp_fiber :
    (∀ {S' S : C} (g : S' ⟶ S) {e e' e'' : Fibre(S)}
      (k : e ⟶ e') (l : e' ⟶ e'')
      (hbase : (totalStackMapHom P g (k ≫ l)).base =
        (totalStackMapHom P g k ≫ totalStackMapHom P g l).base),
      (totalStackMapHom P g (k ≫ l)).fiber =
        (totalStackMapHom P g k ≫ totalStackMapHom P g l).fiber ≫ eqToHom (hbase ▸ rfl)) := by
  intro S' S g e e' e'' k l hbase
  have hbase' := totalStack_map_comp_base P g k l
  have hproof : hbase = hbase' := Subsingleton.elim _ _
  cases hproof
  let J_obj : ∀ (T : C), Fibre(T) → P.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let J_hom : ∀ {T : C} {e e' : Fibre(T)}, (e ⟶ e') → (J_obj T e ⟶ J_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let L_P (g : S' ⟶ S) (e : Fibre(S)) :
      J_obj S' ((totalStackMapObj P g) e) ⟶ J_obj S e :=
    cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
  have J_comp : ∀ {T : C} {a b c : Fibre(T)} (f : a ⟶ b) (q : b ⟶ c),
      J_hom (f ≫ q) = J_hom f ≫ J_hom q := by
    intro T a b c f q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_comp f.base q.base) ?_
    let p : P.obj ⟨op ((ι X T).obj c.base)⟩ := c.fiber
    let qf : P.obj ⟨op ((ι X T).obj b.base)⟩ := b.fiber
    let r : P.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let ff : r ⟶ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.obj qf := f.fiber
    let gf : qf ⟶ (P.map ((ι X T).map q.base).op.toLoc).toFunctor.obj p := q.fiber
    change ff ≫ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.map gf ≫
        ((P.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map f.base).op.toLoc).inv ≫
          P.map₂ (eqToHom (congrArg (fun u : (ι X T).obj a.base ⟶ (ι X T).obj c.base => u.op.toLoc)
            ((ι X T).map_comp f.base q.base).symm))).toNatTrans.app p =
      (ff ≫ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.map gf ≫
        (P.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map f.base).op.toLoc).inv.toNatTrans.app p) ≫
        eqToHom _
    rw [Cat.Hom₂.comp_app, Category.assoc, Category.assoc]
    congr 3
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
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
  have cancel_L_P : ∀ {a : Fibre(S')} {α β : a ⟶ totalStackMapObj P g e''},
      J_hom α ≫ L_P g e'' = J_hom β ≫ L_P g e'' → α = β := by
    intro a α β h
    have hbase : α.base = β.base := by
      have hx : (ι X S').map α.base ≫ cartesianLift (F := X) e''.base g =
          (ι X S').map β.base ≫ cartesianLift (F := X) e''.base g :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      have hxf := Pseudofunctor.CoGrothendieck.Hom.congr hx
      change (α.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv) ≫
          (X.map (𝟙 S').op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e''.base).inv =
        ((β.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv) ≫
          (X.map (𝟙 S').op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e''.base).inv) ≫
          eqToHom rfl at hxf
      rw [CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id] at hxf
      erw [Category.id_comp] at hxf
      exact (cancel_mono (((Cat.Hom.toNatIso (X.mapId ⟨op S'⟩)).app _).inv)).mp
        ((cancel_mono (((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 S').op.toLoc)).app e''.base).inv)).mp hxf)
    cases α with | mk αb αf =>
    cases β with | mk βb βf =>
    dsimp at hbase
    subst hbase
    have hpf := Pseudofunctor.CoGrothendieck.Hom.congr h
    let p : P.obj ⟨op ⟨S, e''.base⟩⟩ := e''.fiber
    let a0 : P.obj ⟨op ((ι X S').obj a.base)⟩ := a.fiber
    let αf' : a0 ⟶ (P.map ((ι X S').map αb).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) e''.base g).op.toLoc).toFunctor.obj p) := αf
    let βf' : a0 ⟶ (P.map ((ι X S').map αb).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) e''.base g).op.toLoc).toFunctor.obj p) := βf
    change αf' ≫ (P.map ((ι X S').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X S').map αb) (cartesianLift (F := X) e''.base g) p).inv =
      (βf' ≫ (P.map ((ι X S').map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X S').map αb) (cartesianLift (F := X) e''.base g) p).inv) ≫
        eqToHom rfl at hpf
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hpf
    rw [eqToHom_refl, Category.comp_id] at hpf
    have hfeq : αf' = βf' :=
      (cancel_mono (pbComp ((ι X S').map αb) (cartesianLift (F := X) e''.base g) p).inv).mp hpf
    exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk αb) hfeq
  have hJ : J_hom (totalStackMapHom P g (k ≫ l)) ≫ L_P g e'' =
      J_hom (totalStackMapHom P g k ≫ totalStackMapHom P g l) ≫ L_P g e'' := by
    calc
      _ = L_P g e ≫ J_hom (k ≫ l) := J_mapHom (k ≫ l)
      _ = L_P g e ≫ J_hom k ≫ J_hom l := by rw [J_comp k l]
      _ = (L_P g e ≫ J_hom k) ≫ J_hom l := (Category.assoc _ _ _).symm
      _ = (J_hom (totalStackMapHom P g k) ≫ L_P g e') ≫ J_hom l := by
        rw [← J_mapHom k]
      _ = J_hom (totalStackMapHom P g k) ≫ (L_P g e' ≫ J_hom l) :=
        Category.assoc _ _ _
      _ = J_hom (totalStackMapHom P g k) ≫
          (J_hom (totalStackMapHom P g l) ≫ L_P g e'') := by rw [← J_mapHom l]
      _ = (J_hom (totalStackMapHom P g k) ≫ J_hom (totalStackMapHom P g l)) ≫
          L_P g e'' := (Category.assoc _ _ _).symm
      _ = _ := by rw [← J_comp]
  have hEq := cancel_L_P hJ
  have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr hEq
  change (totalStackMapHom P g (k ≫ l)).fiber =
    (totalStackMapHom P g k ≫ totalStackMapHom P g l).fiber ≫ eqToHom (hbase ▸ rfl) at hfiber
  exact hfiber

end HodgeAtoms.Stack
