module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_laws
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

def totalStackMapId (S : C) : totalStackMap P (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun e => ⟨totalStackMapIdHom P S e, totalStackMapIdInv P S e,
      (totalStack_comparison_laws P).1 S e, (totalStack_comparison_laws P).2.1 S e⟩)
    (fun k => (totalStack_comparison_laws P).2.2.1 S k)

/- `h ≫ g` is the composite `g ∘ h`: restrict first along `g`, then along `h`. -/
def totalStackMapComp {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) :
    totalStackMap P (h ≫ g) ≅ totalStackMap P g ⋙ totalStackMap P h :=
  NatIso.ofComponents
    (fun e => ⟨totalStackMapCompHom P g h e, totalStackMapCompInv P g h e,
      (totalStack_comparison_laws P).2.2.2.1 g h e, (totalStack_comparison_laws P).2.2.2.2.1 g h e⟩)
    (fun k => (totalStack_comparison_laws P).2.2.2.2.2 g h k)

@[blueprint "total_stack_coherence"]
theorem totalStack_coherence :
    (∀ {S₃ S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (k : S₃ ⟶ S₂),
      (Cat.Hom.isoMk (totalStackMapComp P (h ≫ g) k)).hom ≫
        (Cat.Hom.isoMk (totalStackMapComp P g h)).hom ▷ (totalStackMap P k).toCatHom ≫
        (α_ (totalStackMap P g).toCatHom (totalStackMap P h).toCatHom
          (totalStackMap P k).toCatHom).hom ≫
        (totalStackMap P g).toCatHom ◁
          (Cat.Hom.isoMk (totalStackMapComp P h k)).inv ≫
        (Cat.Hom.isoMk (totalStackMapComp P g (k ≫ h))).inv = eqToHom (by simp)) ∧
    (∀ {S₁ S₀ : C} (g : S₁ ⟶ S₀),
      (Cat.Hom.isoMk (totalStackMapComp P (𝟙 S₀) g)).hom ≫
        (Cat.Hom.isoMk (totalStackMapId P S₀)).hom ▷ (totalStackMap P g).toCatHom ≫
        (λ_ (totalStackMap P g).toCatHom).hom = eqToHom (by simp)) ∧
    (∀ {S₁ S₀ : C} (g : S₁ ⟶ S₀),
      (Cat.Hom.isoMk (totalStackMapComp P g (𝟙 S₁))).hom ≫
        (totalStackMap P g).toCatHom ◁ (Cat.Hom.isoMk (totalStackMapId P S₁)).hom ≫
        (ρ_ (totalStackMap P g).toCatHom).hom = eqToHom (by simp)) := by
  let J_obj : ∀ (T : C),
      Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P) → P.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let J_hom : ∀ {T : C} {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)},
      (e ⟶ e') → (J_obj T e ⟶ J_obj T e') :=
    fun k => ⟨(ι X _).map k.base, k.fiber⟩
  let L_P : ∀ {T S : C} (g : T ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      J_obj T ((totalStackMap P g).obj e) ⟶ J_obj S e :=
    fun g e => cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
  have J_id : ∀ {T : C} (e : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)),
      J_hom (𝟙 e) = 𝟙 (J_obj T e) := by
    intro T e
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_id e.base) ?_
    let p : P.obj ⟨op ((ι X T).obj e.base)⟩ := e.fiber
    change ((P.mapId ⟨op ((ι X T).obj e.base)⟩).inv ≫
        P.map₂ (eqToHom (congrArg (fun f : (ι X T).obj e.base ⟶ (ι X T).obj e.base => f.op.toLoc)
          ((ι X T).map_id e.base).symm))).toNatTrans.app p =
      (P.mapId ⟨op ((ι X T).obj e.base)⟩).inv.toNatTrans.app p ≫ eqToHom _
    rw [Cat.Hom₂.comp_app]
    congr 1
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
  have J_comp : ∀ {T : C} {a b c : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      (f : a ⟶ b) (g : b ⟶ c), J_hom (f ≫ g) = J_hom f ≫ J_hom g := by
    intro T a b c f g
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_comp f.base g.base) ?_
    let p : P.obj ⟨op ((ι X T).obj c.base)⟩ := c.fiber
    let q : P.obj ⟨op ((ι X T).obj b.base)⟩ := b.fiber
    let r : P.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let ff : r ⟶ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.obj q := f.fiber
    let gf : q ⟶ (P.map ((ι X T).map g.base).op.toLoc).toFunctor.obj p := g.fiber
    change ff ≫ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.map gf ≫
        ((P.mapComp ((ι X T).map g.base).op.toLoc ((ι X T).map f.base).op.toLoc).inv ≫
          P.map₂ (eqToHom (congrArg (fun u : (ι X T).obj a.base ⟶ (ι X T).obj c.base => u.op.toLoc)
            ((ι X T).map_comp f.base g.base).symm))).toNatTrans.app p =
      (ff ≫ (P.map ((ι X T).map f.base).op.toLoc).toFunctor.map gf ≫
        (P.mapComp ((ι X T).map g.base).op.toLoc ((ι X T).map f.base).op.toLoc).inv.toNatTrans.app p) ≫
        eqToHom _
    rw [Cat.Hom₂.comp_app, Category.assoc, Category.assoc]
    congr 3
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
  have J_mapHom : ∀ {T S : C} (g : T ⟶ S)
      {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)} (k : e ⟶ e'),
      J_hom ((totalStackMap P g).map k) ≫ L_P g e' = L_P g e ≫ J_hom k := by
    intro T S g e e' k
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cartesianLift_comp_ι_map g k.base).symm ?_
    let p : P.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
    let p' : P.obj ⟨op ⟨S, e'.base⟩⟩ := e'.fiber
    let kf : p ⟶ (P.map ((ι X S).map k.base).op.toLoc).toFunctor.obj p' := k.fiber
    change ((P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map kf ≫
        (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map k.base) p').inv ≫
        pbEq (cartesianLift_comp_ι_map g k.base) p' ≫
        (pbComp ((ι X T).map ((X.map g.op.toLoc).toFunctor.map k.base))
          (cartesianLift (F := X) e'.base g) p').hom) ≫
        (P.map ((ι X T).map ((X.map g.op.toLoc).toFunctor.map k.base)).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T).map ((X.map g.op.toLoc).toFunctor.map k.base))
          (cartesianLift (F := X) e'.base g) p').inv =
      (𝟙 _ ≫ (P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map kf ≫
        (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map k.base) p').inv) ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc]
    rfl
  have J_idHom : ∀ (S : C) (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      J_hom (totalStackMapIdHom P S e) = L_P (𝟙 S) e := by
    intro S e
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cart_id S e.base).symm ?_
    change pbEq (cart_id S e.base) e.fiber = 𝟙 _ ≫ eqToHom _
    simp only [Category.id_comp]
  have J_compHom : ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp P)),
      J_hom (totalStackMapCompHom P g h e) ≫ L_P h ((totalStackMap P g).obj e) ≫ L_P g e =
        L_P (h ≫ g) e := by
    intro S₂ S₁ S₀ g h e
    rw [totalStackMapCompHom_eq]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cart_comp g h e.base).symm ?_
    let p : P.obj ⟨op ⟨S₀, e.base⟩⟩ := e.fiber
    change (pbEq (cart_comp g h e.base) p ≫
        (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base))
          (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
            cartesianLift (F := X) e.base g) p).hom ≫
        (P.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
          (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
            (cartesianLift (F := X) e.base g) p).hom) ≫
        (P.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
          (𝟙 _ ≫ (P.map (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h).op.toLoc).toFunctor.map (𝟙 _) ≫
            (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
              (cartesianLift (F := X) e.base g) p).inv) ≫
        (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base))
          (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
            cartesianLift (F := X) e.base g) p).inv =
      𝟙 _ ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    rfl
  have J_compInv : ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp P)),
      J_hom (totalStackMapCompInv P g h e) ≫ L_P (h ≫ g) e =
        L_P h ((totalStackMap P g).obj e) ≫ L_P g e := by
    intro S₂ S₁ S₀ g h e
    rw [← J_compHom g h e, ← Category.assoc, ← J_comp,
      (totalStack_comparison_laws P).2.2.2.2.1 g h e, J_id, Category.id_comp]
  have cancel_L_P : ∀ {T S : C} (g : T ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P))
      {a : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      {α β : a ⟶ (totalStackMap P g).obj e},
      J_hom α ≫ L_P g e = J_hom β ≫ L_P g e → α = β := by
    intro T S g e a α β h
    have hbase : α.base = β.base := by
      have hx : (ι X T).map α.base ≫ cartesianLift (F := X) e.base g =
          (ι X T).map β.base ≫ cartesianLift (F := X) e.base g :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      have hxf := Pseudofunctor.CoGrothendieck.Hom.congr hx
      change (α.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app _).inv) ≫
          (X.map (𝟙 T).op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 T).op.toLoc)).app e.base).inv =
        ((β.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app _).inv) ≫
          (X.map (𝟙 T).op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 T).op.toLoc)).app e.base).inv) ≫
          eqToHom rfl at hxf
      rw [CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id] at hxf
      erw [Category.id_comp] at hxf
      exact (cancel_mono (((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app _).inv)).mp
        ((cancel_mono (((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 T).op.toLoc)).app e.base).inv)).mp hxf)
    cases α with | mk αb αf =>
    cases β with | mk βb βf =>
    dsimp at hbase
    subst hbase
    have hpf := Pseudofunctor.CoGrothendieck.Hom.congr h
    let p : P.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
    let a0 : P.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let αf' : a0 ⟶ (P.map ((ι X T).map αb).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.obj p) := αf
    let βf' : a0 ⟶ (P.map ((ι X T).map αb).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.obj p) := βf
    change αf' ≫ (P.map ((ι X T).map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T).map αb) (cartesianLift (F := X) e.base g) p).inv =
      (βf' ≫ (P.map ((ι X T).map αb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T).map αb) (cartesianLift (F := X) e.base g) p).inv) ≫
        eqToHom rfl at hpf
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hpf
    rw [eqToHom_refl, Category.comp_id] at hpf
    have hfeq : αf' = βf' :=
      (cancel_mono (pbComp ((ι X T).map αb) (cartesianLift (F := X) e.base g) p).inv).mp hpf
    exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk αb) hfeq
  have eqToHom_L_P : ∀ {T S : C} {g₁ g₂ : T ⟶ S} (hg : g₁ = g₂)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      J_hom (eqToHom (congrArg (fun f => (totalStackMap P f).obj e) hg)) ≫ L_P g₂ e = L_P g₁ e := by
    intro T S g₁ g₂ hg e
    subst hg
    simp [J_id]
  refine ⟨?_, ?_, ?_⟩
  · intro S₃ S₂ S₁ S₀ g h k
    ext e
    simp
    apply cancel_L_P ((k ≫ h) ≫ g) e
    have h1 : (totalStackMapComp P (h ≫ g) k).hom.app e = totalStackMapCompHom P (h ≫ g) k e := rfl
    have h2 : (totalStackMapComp P g h).hom.app e = totalStackMapCompHom P g h e := rfl
    have h3 : (totalStackMapComp P h k).inv.app ((totalStackMap P g).obj e) =
        totalStackMapCompInv P h k ((totalStackMap P g).obj e) := rfl
    have h4 : (totalStackMapComp P g (k ≫ h)).inv.app e = totalStackMapCompInv P g (k ≫ h) e := rfl
    rw [h1, h2, h3, h4]
    simp only [J_comp, Category.assoc]
    calc J_hom (totalStackMapCompHom P (h ≫ g) k e) ≫
          J_hom ((totalStackMap P k).map (totalStackMapCompHom P g h e)) ≫
          J_hom (totalStackMapCompInv P h k ((totalStackMap P g).obj e)) ≫
          J_hom (totalStackMapCompInv P g (k ≫ h) e) ≫ L_P ((k ≫ h) ≫ g) e
      _ = J_hom (totalStackMapCompHom P (h ≫ g) k e) ≫
            J_hom ((totalStackMap P k).map (totalStackMapCompHom P g h e)) ≫
            J_hom (totalStackMapCompInv P h k ((totalStackMap P g).obj e)) ≫
            L_P (k ≫ h) ((totalStackMap P g).obj e) ≫ L_P g e := by
        rw [J_compInv g (k ≫ h) e]
      _ = J_hom (totalStackMapCompHom P (h ≫ g) k e) ≫
            J_hom ((totalStackMap P k).map (totalStackMapCompHom P g h e)) ≫
            L_P k ((totalStackMap P h).obj ((totalStackMap P g).obj e)) ≫
            L_P h ((totalStackMap P g).obj e) ≫ L_P g e := by
        rw [← Category.assoc (J_hom (totalStackMapCompInv P h k _)),
          J_compInv h k ((totalStackMap P g).obj e), Category.assoc]
      _ = J_hom (totalStackMapCompHom P (h ≫ g) k e) ≫
            L_P k ((totalStackMap P (h ≫ g)).obj e) ≫
            J_hom (totalStackMapCompHom P g h e) ≫
            L_P h ((totalStackMap P g).obj e) ≫ L_P g e := by
        rw [← Category.assoc (J_hom ((totalStackMap P k).map _)),
          J_mapHom k (totalStackMapCompHom P g h e), Category.assoc]
      _ = J_hom (totalStackMapCompHom P (h ≫ g) k e) ≫
            L_P k ((totalStackMap P (h ≫ g)).obj e) ≫ L_P (h ≫ g) e := by
        rw [J_compHom g h e]
      _ = L_P (k ≫ (h ≫ g)) e := J_compHom (h ≫ g) k e
      _ = J_hom (eqToHom _) ≫ L_P ((k ≫ h) ≫ g) e :=
        (eqToHom_L_P (Category.assoc k h g).symm e).symm
  · intro S₁ S₀ g
    ext e
    simp
    apply cancel_L_P g e
    have h1 : (totalStackMapComp P (𝟙 S₀) g).hom.app e = totalStackMapCompHom P (𝟙 S₀) g e := rfl
    have h2 : (totalStackMapId P S₀).hom.app e = totalStackMapIdHom P S₀ e := rfl
    rw [h1, h2]
    simp only [J_comp, Category.assoc]
    rw [J_mapHom g (totalStackMapIdHom P S₀ e), J_idHom S₀ e, J_compHom (𝟙 S₀) g e]
    exact (eqToHom_L_P (Category.comp_id g) e).symm
  · intro S₁ S₀ g
    ext e
    simp
    apply cancel_L_P g e
    change J_hom ((totalStackMapComp P g (𝟙 S₁)).hom.app e ≫
        totalStackMapIdHom P S₁ ((totalStackMap P g).obj e) ≫ 𝟙 _) ≫ L_P g e = _
    simp only [Category.comp_id]
    have h1 : (totalStackMapComp P g (𝟙 S₁)).hom.app e = totalStackMapCompHom P g (𝟙 S₁) e := rfl
    rw [h1, J_comp, Category.assoc, J_idHom S₁ ((totalStackMap P g).obj e), J_compHom g (𝟙 S₁) e]
    exact (eqToHom_L_P (Category.id_comp g) e).symm

end HodgeAtoms.Stack
