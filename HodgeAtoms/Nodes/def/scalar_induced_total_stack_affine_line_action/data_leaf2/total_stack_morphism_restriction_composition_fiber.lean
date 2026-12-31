module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

local notation "induced(" T ")" =>
  Pseudofunctor.CoGrothendieck.map
    (Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (ι X T))) α)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_morphism_restriction_composition_fiber"]
theorem totalStackMorphism_restriction_comp_app_fiber
    {T U V : C} (f : U ⟶ T) (g : V ⟶ U) (e : (totalStack P).obj ⟨op T⟩)
    (hbase :
      ((totalStackMorphismRestrictionApp α (g ≫ f) e).hom ≫
          totalStackMapCompHom Q f g (induced(T).obj e)).base =
        (induced(V).map (totalStackMapCompHom P f g e) ≫
          (totalStackMorphismRestrictionApp α g ((totalStackMap P f).obj e)).hom ≫
            (totalStackMap Q g).map (totalStackMorphismRestrictionApp α f e).hom).base) :
    ((totalStackMorphismRestrictionApp α (g ≫ f) e).hom ≫
        totalStackMapCompHom Q f g (induced(T).obj e)).fiber =
      (induced(V).map (totalStackMapCompHom P f g e) ≫
        (totalStackMorphismRestrictionApp α g ((totalStackMap P f).obj e)).hom ≫
          (totalStackMap Q g).map (totalStackMorphismRestrictionApp α f e).hom).fiber ≫
        eqToHom (hbase ▸ rfl) := by
  let JP_obj : ∀ (T : C), Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P) → P.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let JQ_obj : ∀ (T : C), Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q) → Q.CoGrothendieck :=
    fun T e => ⟨(ι X T).obj e.base, e.fiber⟩
  let JP_hom : ∀ {T : C} {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)},
      (e ⟶ e') → (JP_obj T e ⟶ JP_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let JQ_hom : ∀ {T : C} {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)},
      (e ⟶ e') → (JQ_obj T e ⟶ JQ_obj T e') :=
    fun q => ⟨(ι X _).map q.base, q.fiber⟩
  let LP : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      JP_obj S' ((totalStackMap P g).obj e) ⟶ JP_obj S e :=
    fun g e => cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
  let LQ : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)),
      JQ_obj S' ((totalStackMap Q g).obj e) ⟶ JQ_obj S e :=
    fun g e => cartesianLift (F := Q) e.fiber (cartesianLift (F := X) e.base g)
  have JQ_fiber : ∀ {T : C} {a b : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
      (q : a ⟶ b), (JQ_hom q).fiber = q.fiber := fun _ => rfl
  have JQ_base : ∀ {T : C} {a b : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
      (q : a ⟶ b), (JQ_hom q).base = (ι X T).map q.base := fun _ => rfl
  have JP_fiber : ∀ {T : C} {a b : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      (q : a ⟶ b), (JP_hom q).fiber = q.fiber := fun _ => rfl
  have JP_base : ∀ {T : C} {a b : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      (q : a ⟶ b), (JP_hom q).base = (ι X T).map q.base := fun _ => rfl
  have LQ_fiber : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)),
      (LQ g e).fiber = 𝟙 _ := fun _ _ => rfl
  have LQ_base : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)),
      (LQ g e).base = cartesianLift (F := X) e.base g := fun _ _ => rfl
  have LP_fiber : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      (LP g e).fiber = 𝟙 _ := fun _ _ => rfl
  have LP_base : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      (LP g e).base = cartesianLift (F := X) e.base g := fun _ _ => rfl
  have JP_comp : ∀ {T : C} {a b c : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      (p : a ⟶ b) (q : b ⟶ c),
      JP_hom (p ≫ q) = JP_hom p ≫ JP_hom q := by
    intro T a b c p q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_comp p.base q.base) ?_
    let pp : P.obj ⟨op ((ι X T).obj c.base)⟩ := c.fiber
    let qf : P.obj ⟨op ((ι X T).obj b.base)⟩ := b.fiber
    let r : P.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let ff : r ⟶ (P.map ((ι X T).map p.base).op.toLoc).toFunctor.obj qf := p.fiber
    let gf : qf ⟶ (P.map ((ι X T).map q.base).op.toLoc).toFunctor.obj pp := q.fiber
    change ff ≫ (P.map ((ι X T).map p.base).op.toLoc).toFunctor.map gf ≫
        ((P.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map p.base).op.toLoc).inv ≫
          P.map₂ (eqToHom (congrArg (fun u : (ι X T).obj a.base ⟶ (ι X T).obj c.base => u.op.toLoc)
            ((ι X T).map_comp p.base q.base).symm))).toNatTrans.app pp =
      (ff ≫ (P.map ((ι X T).map p.base).op.toLoc).toFunctor.map gf ≫
        (P.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map p.base).op.toLoc).inv.toNatTrans.app pp) ≫
        eqToHom _
    rw [Cat.Hom₂.comp_app, Category.assoc, Category.assoc]
    congr 3
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
  have JQ_comp : ∀ {T : C} {a b c : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
      (p : a ⟶ b) (q : b ⟶ c),
      JQ_hom (p ≫ q) = JQ_hom p ≫ JQ_hom q := by
    intro T a b c p q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ((ι X T).map_comp p.base q.base) ?_
    let pp : Q.obj ⟨op ((ι X T).obj c.base)⟩ := c.fiber
    let qf : Q.obj ⟨op ((ι X T).obj b.base)⟩ := b.fiber
    let r : Q.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let ff : r ⟶ (Q.map ((ι X T).map p.base).op.toLoc).toFunctor.obj qf := p.fiber
    let gf : qf ⟶ (Q.map ((ι X T).map q.base).op.toLoc).toFunctor.obj pp := q.fiber
    change ff ≫ (Q.map ((ι X T).map p.base).op.toLoc).toFunctor.map gf ≫
        ((Q.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map p.base).op.toLoc).inv ≫
          Q.map₂ (eqToHom (congrArg (fun u : (ι X T).obj a.base ⟶ (ι X T).obj c.base => u.op.toLoc)
            ((ι X T).map_comp p.base q.base).symm))).toNatTrans.app pp =
      (ff ≫ (Q.map ((ι X T).map p.base).op.toLoc).toFunctor.map gf ≫
        (Q.mapComp ((ι X T).map q.base).op.toLoc ((ι X T).map p.base).op.toLoc).inv.toNatTrans.app pp) ≫
        eqToHom _
    rw [Cat.Hom₂.comp_app, Category.assoc, Category.assoc]
    congr 3
    erw [PrelaxFunctor.map₂_eqToHom]
    simp only [Cat.Hom₂.eqToHom_toNatTrans, CategoryTheory.eqToHom_app]
  have JQ_mapHom : ∀ {S' S : C} (g : S' ⟶ S)
      {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)}
      (q : e ⟶ e'),
      JQ_hom (totalStackMapHom Q g q) ≫ LQ g e' = LQ g e ≫ JQ_hom q := by
    intro S' S g e e' q
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (cartesianLift_comp_ι_map g q.base).symm ?_
    let p : Q.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
    let p' : Q.obj ⟨op ⟨S, e'.base⟩⟩ := e'.fiber
    let qf : p ⟶ (Q.map ((ι X S).map q.base).op.toLoc).toFunctor.obj p' := q.fiber
    change ((Q.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
        (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) p').inv ≫
        pbEq (cartesianLift_comp_ι_map g q.base) p' ≫
        (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
          (cartesianLift (F := X) e'.base g) p').hom) ≫
        (Q.map ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base)).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
          (cartesianLift (F := X) e'.base g) p').inv =
      (𝟙 _ ≫ (Q.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
        (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) p').inv) ≫ eqToHom _
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc]
  have JP_compHom : ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp P)),
      JP_hom (totalStackMapCompHom P g h e) ≫ LP h ((totalStackMap P g).obj e) ≫ LP g e =
        LP (h ≫ g) e := by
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
  have JQ_compHom : ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp Q)),
      JQ_hom (totalStackMapCompHom Q g h e) ≫ LQ h ((totalStackMap Q g).obj e) ≫ LQ g e =
        LQ (h ≫ g) e := by
    intro S₂ S₁ S₀ g h e
    rw [totalStackMapCompHom_eq]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (cart_comp g h e.base).symm ?_
    let p : Q.obj ⟨op ⟨S₀, e.base⟩⟩ := e.fiber
    change (pbEq (cart_comp g h e.base) p ≫
        (pbComp ((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base))
          (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h ≫
            cartesianLift (F := X) e.base g) p).hom ≫
        (Q.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
          (pbComp (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h)
            (cartesianLift (F := X) e.base g) p).hom) ≫
        (Q.map (((ι X S₂).map ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc h.op.toLoc)).hom.app e.base)).op.toLoc)).toFunctor.map
          (𝟙 _ ≫ (Q.map (cartesianLift (F := X) ((X.map g.op.toLoc).toFunctor.obj e.base) h).op.toLoc).toFunctor.map (𝟙 _) ≫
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
  have J_induced : ∀ {T : C} {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      (k : e ⟶ e'),
      JQ_hom (induced(T).map k) =
        (Pseudofunctor.CoGrothendieck.map α).map (JP_hom k) := by
    intro T e e' k
    rfl
  have J_app_f : JQ_hom (totalStackMorphismRestrictionApp α f e).hom ≫
      LQ f (induced(T).obj e) =
        (Pseudofunctor.CoGrothendieck.map α).map (LP f e) :=
    totalStackMorphism_restriction_app_lift α f e
  have J_app_g : JQ_hom (totalStackMorphismRestrictionApp α g ((totalStackMap P f).obj e)).hom ≫
      LQ g (induced(U).obj ((totalStackMap P f).obj e)) =
        (Pseudofunctor.CoGrothendieck.map α).map (LP g ((totalStackMap P f).obj e)) :=
    totalStackMorphism_restriction_app_lift α g ((totalStackMap P f).obj e)
  have J_app_gf : JQ_hom (totalStackMorphismRestrictionApp α (g ≫ f) e).hom ≫
      LQ (g ≫ f) (induced(T).obj e) =
        (Pseudofunctor.CoGrothendieck.map α).map (LP (g ≫ f) e) :=
    totalStackMorphism_restriction_app_lift α (g ≫ f) e
  have totalStackMapObj_eq : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)),
      (totalStackMap Q g).obj e = totalStackMapObj Q g e := fun _ _ => rfl
  have totalStackMapObj_eq_P : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      (totalStackMap P g).obj e = totalStackMapObj P g e := fun _ _ => rfl
  have JQ_compHomObj : ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp Q)),
      JQ_hom (totalStackMapCompHom Q g h e) ≫ LQ h (totalStackMapObj Q g e) ≫ LQ g e =
        LQ (h ≫ g) e := fun {S₂ S₁ S₀} g h e => JQ_compHom g h e
  have JP_compHomObj : ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp P)),
      JP_hom (totalStackMapCompHom P g h e) ≫ LP h (totalStackMapObj P g e) ≫ LP g e =
        LP (h ≫ g) e := fun {S₂ S₁ S₀} g h e => JP_compHom g h e
  have J_app_gObj : JQ_hom (totalStackMorphismRestrictionApp α g (totalStackMapObj P f e)).hom ≫
      LQ g (induced(U).obj (totalStackMapObj P f e)) =
        (Pseudofunctor.CoGrothendieck.map α).map (LP g (totalStackMapObj P f e)) :=
    J_app_g
  have cancel_LQ : ∀ {T S : C} (g : T ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q))
      {a : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
      {p r : a ⟶ (totalStackMap Q g).obj e},
      JQ_hom p ≫ LQ g e = JQ_hom r ≫ LQ g e → p = r := by
    intro T S g e a p r h
    have hbase : p.base = r.base := by
      have hx : (ι X T).map p.base ≫ cartesianLift (F := X) e.base g =
          (ι X T).map r.base ≫ cartesianLift (F := X) e.base g :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      have hxf := Pseudofunctor.CoGrothendieck.Hom.congr hx
      change (p.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app _).inv) ≫
          (X.map (𝟙 T).op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 T).op.toLoc)).app e.base).inv =
        ((r.base ≫ ((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app _).inv) ≫
          (X.map (𝟙 T).op.toLoc).toFunctor.map (𝟙 _) ≫
          ((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 T).op.toLoc)).app e.base).inv) ≫
          eqToHom rfl at hxf
      rw [CategoryTheory.Functor.map_id, eqToHom_refl, Category.comp_id] at hxf
      erw [Category.id_comp] at hxf
      exact (cancel_mono (((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app _).inv)).mp
        ((cancel_mono (((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 T).op.toLoc)).app e.base).inv)).mp hxf)
    cases p with | mk pb pf =>
    cases r with | mk rb rf =>
    dsimp at hbase
    subst hbase
    have hpf := Pseudofunctor.CoGrothendieck.Hom.congr h
    let pp : Q.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
    let a0 : Q.obj ⟨op ((ι X T).obj a.base)⟩ := a.fiber
    let pf' : a0 ⟶ (Q.map ((ι X T).map pb).op.toLoc).toFunctor.obj
        ((Q.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.obj pp) := pf
    let rf' : a0 ⟶ (Q.map ((ι X T).map pb).op.toLoc).toFunctor.obj
        ((Q.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.obj pp) := rf
    change pf' ≫ (Q.map ((ι X T).map pb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T).map pb) (cartesianLift (F := X) e.base g) pp).inv =
      (rf' ≫ (Q.map ((ι X T).map pb).op.toLoc).toFunctor.map (𝟙 _) ≫
        (pbComp ((ι X T).map pb) (cartesianLift (F := X) e.base g) pp).inv) ≫
        eqToHom rfl at hpf
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hpf
    rw [eqToHom_refl, Category.comp_id] at hpf
    have hfeq : pf' = rf' :=
      (cancel_mono (pbComp ((ι X T).map pb) (cartesianLift (F := X) e.base g) pp).inv).mp hpf
    exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk pb) hfeq
  have cancel_QCo : ∀ {S₁ S₀ : C} (g : S₁ ⟶ S₀)
      (e : Pseudofunctor.CoGrothendieck ((ι X S₀).op.toPseudofunctor.comp Q))
      {a : Q.CoGrothendieck}
      {ψ₁ ψ₂ : a ⟶ JQ_obj S₁ ((totalStackMap Q g).obj e)},
      ψ₁ ≫ LQ g e = ψ₂ ≫ LQ g e → ψ₁.base = ψ₂.base → ψ₁ = ψ₂ := by
    intro S₁ S₀ g e a ψ₁ ψ₂ h heq
    cases ψ₁ with | mk b₁ f₁ =>
    cases ψ₂ with | mk b₂ f₂ =>
    dsimp at heq
    subst heq
    have hf := Pseudofunctor.CoGrothendieck.Hom.congr h
    change f₁ ≫ (Q.map b₁.op.toLoc).toFunctor.map (𝟙 _) ≫
        (Q.mapComp (cartesianLift (F := X) e.base g).op.toLoc b₁.op.toLoc).inv.toNatTrans.app e.fiber =
      (f₂ ≫ (Q.map b₁.op.toLoc).toFunctor.map (𝟙 _) ≫
        (Q.mapComp (cartesianLift (F := X) e.base g).op.toLoc b₁.op.toLoc).inv.toNatTrans.app e.fiber) ≫
        eqToHom rfl at hf
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hf
    rw [eqToHom_refl, Category.comp_id] at hf
    have : IsIso ((Q.mapComp (cartesianLift (F := X) e.base g).op.toLoc
        b₁.op.toLoc).inv.toNatTrans.app e.fiber) :=
      NatIso.isIso_app_of_isIso _ _
    have hfeq : f₁ = f₂ :=
      (cancel_mono ((Q.mapComp (cartesianLift (F := X) e.base g).op.toLoc
        b₁.op.toLoc).inv.toNatTrans.app e.fiber)).mp hf
    exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk b₁) hfeq
  have H : (totalStackMorphismRestrictionApp α (g ≫ f) e).hom ≫
      totalStackMapCompHom Q f g (induced(T).obj e) =
        induced(V).map (totalStackMapCompHom P f g e) ≫
          (totalStackMorphismRestrictionApp α g ((totalStackMap P f).obj e)).hom ≫
            (totalStackMap Q g).map (totalStackMorphismRestrictionApp α f e).hom := by
    apply cancel_LQ g ((totalStackMap Q f).obj (induced(T).obj e))
    apply cancel_QCo f (induced(T).obj e)
    · simp [totalStackMap, JQ_comp, JQ_compHomObj, J_app_gf, JQ_mapHom, J_induced, J_app_f]
      rw [← JP_compHomObj f g e]
      simp only [CategoryTheory.Functor.map_comp]
      rw [← J_app_gObj]
      simp only [Category.assoc]
    · change (ι X V).map ((totalStackMorphismRestrictionApp α (g ≫ f) e).hom ≫
          totalStackMapCompHom Q f g (induced(T).obj e)).base ≫
        cartesianLift (F := X) ((X.map f.op.toLoc).toFunctor.obj e.base) g =
        (ι X V).map (induced(V).map (totalStackMapCompHom P f g e) ≫
          (totalStackMorphismRestrictionApp α g ((totalStackMap P f).obj e)).hom ≫
            (totalStackMap Q g).map (totalStackMorphismRestrictionApp α f e).hom).base ≫
        cartesianLift (F := X) ((X.map f.op.toLoc).toFunctor.obj e.base) g
      rw [hbase]
  have hproof : hbase = congrArg Pseudofunctor.CoGrothendieck.Hom.base H := Subsingleton.elim _ _
  cases hproof
  exact Pseudofunctor.CoGrothendieck.Hom.congr H

end HodgeAtoms.Stack
