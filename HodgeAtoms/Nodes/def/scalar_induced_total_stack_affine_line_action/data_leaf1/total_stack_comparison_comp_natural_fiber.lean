module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_comparison_comp_natural_base
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

public section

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

/-- In the naturality square for the canonical forward composition comparison, supplied by
`totalStackMapCompHom`, of total-fibre restrictions, equality of the base components implies
equality of the fibre components after transport along that equality. -/
@[blueprint "total_stack_comparison_comp_natural_fiber"]
theorem totalStack_comparison_comp_natural_fiber :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    {e e' : Fibre(S₀)} (k : e ⟶ e')
    (hbase :
        ((totalStackMap P (h ≫ g)).map k ≫ totalStackMapCompHom P g h e').base =
          (totalStackMapCompHom P g h e ≫
            (totalStackMap P h).map ((totalStackMap P g).map k)).base),
      ((totalStackMap P (h ≫ g)).map k ≫ totalStackMapCompHom P g h e').fiber =
        (totalStackMapCompHom P g h e ≫
          (totalStackMap P h).map ((totalStackMap P g).map k)).fiber ≫
            eqToHom (hbase ▸ rfl) := by
  intro S₂ S₁ S₀ g h e e' k hbase
  have hbase' := totalStack_comparison_comp_natural_base P g h k
  have hproof : hbase = hbase' := Subsingleton.elim _ _
  cases hproof
  cases k with
  | mk kb kf =>
  let J_obj : ∀ (T : C), Fibre(T) → P.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let J_hom : ∀ {T : C} {e e' : Fibre(T)}, (e ⟶ e') → (J_obj T e ⟶ J_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let L_P : ∀ {S' S : C} (g : S' ⟶ S) (e : Fibre(S)),
      J_obj S' ((totalStackMap P g).obj e) ⟶ J_obj S e :=
    fun g e => cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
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
  have J_mapHom : ∀ {S' S : C} (g : S' ⟶ S)
      {e e' : Fibre(S)} (q : e ⟶ e'),
      J_hom (totalStackMapHom P g q) ≫ L_P g e' = L_P g e ≫ J_hom q := by
    intro S' S g e e' q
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
    rfl
  have J_compHom : ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁) (e : Fibre(S₀)),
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
  have cancel_L_P : ∀ {T S : C} (g : T ⟶ S) (e : Fibre(S))
      {a : Fibre(T)} {α β : a ⟶ (totalStackMap P g).obj e},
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
  have cancelPLg : ∀ {a : P.CoGrothendieck} (ψ₁ ψ₂ : a ⟶ J_obj S₁ ((totalStackMap P g).obj e')),
      ψ₁ ≫ L_P g e' = ψ₂ ≫ L_P g e' → ψ₁.base = ψ₂.base → ψ₁ = ψ₂ := by
    intro a ψ₁ ψ₂ h heq
    cases ψ₁ with | mk b₁ f₁ =>
    cases ψ₂ with | mk b₂ f₂ =>
    dsimp at heq
    subst heq
    have hf := Pseudofunctor.CoGrothendieck.Hom.congr h
    change f₁ ≫ (P.map b₁.op.toLoc).toFunctor.map (𝟙 _) ≫
        (P.mapComp (cartesianLift (F := X) e'.base g).op.toLoc b₁.op.toLoc).inv.toNatTrans.app e'.fiber =
      (f₂ ≫ (P.map b₁.op.toLoc).toFunctor.map (𝟙 _) ≫
        (P.mapComp (cartesianLift (F := X) e'.base g).op.toLoc b₁.op.toLoc).inv.toNatTrans.app e'.fiber) ≫
        eqToHom rfl at hf
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hf
    rw [eqToHom_refl, Category.comp_id] at hf
    have : IsIso ((P.mapComp (cartesianLift (F := X) e'.base g).op.toLoc
        b₁.op.toLoc).inv.toNatTrans.app e'.fiber) :=
      NatIso.isIso_app_of_isIso _ _
    have hfeq : f₁ = f₂ :=
      (cancel_mono ((P.mapComp (cartesianLift (F := X) e'.base g).op.toLoc
        b₁.op.toLoc).inv.toNatTrans.app e'.fiber)).mp hf
    exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk b₁) hfeq
  have harr : (totalStackMap P (h ≫ g)).map ⟨kb, kf⟩ ≫ totalStackMapCompHom P g h e' =
      totalStackMapCompHom P g h e ≫ (totalStackMap P h).map ((totalStackMap P g).map ⟨kb, kf⟩) := by
    apply cancel_L_P h ((totalStackMap P g).obj e')
    simp only [J_comp, Category.assoc]
    change J_hom (totalStackMapHom P (h ≫ g) ⟨kb, kf⟩) ≫ J_hom (totalStackMapCompHom P g h e') ≫
        L_P h ((totalStackMap P g).obj e') =
      J_hom (totalStackMapCompHom P g h e) ≫
        J_hom (totalStackMapHom P h ((totalStackMap P g).map ⟨kb, kf⟩)) ≫
          L_P h ((totalStackMap P g).obj e')
    erw [J_mapHom h ((totalStackMap P g).map ⟨kb, kf⟩)]
    refine cancelPLg _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc]
      erw [J_compHom g h e']
      erw [J_mapHom (h ≫ g) ⟨kb, kf⟩]
      erw [Category.assoc, Category.assoc]
      erw [J_mapHom g ⟨kb, kf⟩]
      erw [← Category.assoc (L_P h ((totalStackMap P g).obj e)) (L_P g e) (J_hom ⟨kb, kf⟩),
        ← Category.assoc]
      erw [J_compHom]
      rfl
    · simp only [totalStackMapCompHom_eq]
      change (ι X S₂).map ((X.map (h ≫ g).op.toLoc).toFunctor.map kb) ≫
          (ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e'.base) ≫
          cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e'.base) h =
        (ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base) ≫
          cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
          (ι X S₁).map ((X.map g.op.toLoc).toFunctor.map kb)
      erw [cartesianLift_comp_ι_map]
      erw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      congr 1
      exact (Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.naturality kb
  have := Pseudofunctor.CoGrothendieck.Hom.congr harr
  exact this

end HodgeAtoms.Stack
