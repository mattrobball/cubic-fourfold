module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift

@[expose] public noncomputable section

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
@[blueprint "total_stack_morphism_restriction_naturality_fiber"]
theorem totalStackMorphism_restriction_naturality_fiber
    {T U : C} (f : U ⟶ T) {e e' : (totalStack P).obj ⟨op T⟩} (k : e ⟶ e')
    (hbase :
      ((totalStackMap P f ⋙ induced(U)).map k ≫
          (totalStackMorphismRestrictionApp α f e').hom).base =
        ((totalStackMorphismRestrictionApp α f e).hom ≫
          (induced(T) ⋙ totalStackMap Q f).map k).base) :
    ((totalStackMap P f ⋙ induced(U)).map k ≫
        (totalStackMorphismRestrictionApp α f e').hom).fiber =
      ((totalStackMorphismRestrictionApp α f e).hom ≫
        (induced(T) ⋙ totalStackMap Q f).map k).fiber ≫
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
      JQ_hom ((totalStackMap Q g).map q) ≫ LQ g e' = LQ g e ≫ JQ_hom q := by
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
  have JP_mapHom : ∀ {S' S : C} (g : S' ⟶ S)
      {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)}
      (q : e ⟶ e'),
      JP_hom ((totalStackMap P g).map q) ≫ LP g e' = LP g e ≫ JP_hom q := by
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
  have J_induced : ∀ {T : C} {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)}
      (k : e ⟶ e'),
      JQ_hom (induced(T).map k) =
        (Pseudofunctor.CoGrothendieck.map α).map (JP_hom k) := by
    intro T e e' k
    rfl
  have J_app_e : JQ_hom (totalStackMorphismRestrictionApp α f e).hom ≫
      LQ f (induced(T).obj e) =
        (Pseudofunctor.CoGrothendieck.map α).map (LP f e) :=
    totalStackMorphism_restriction_app_lift α f e
  have J_app_e' : JQ_hom (totalStackMorphismRestrictionApp α f e').hom ≫
      LQ f (induced(T).obj e') =
        (Pseudofunctor.CoGrothendieck.map α).map (LP f e') :=
    totalStackMorphism_restriction_app_lift α f e'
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
  have Htotal : JQ_hom ((totalStackMap P f ⋙ induced(U)).map k ≫
        (totalStackMorphismRestrictionApp α f e').hom) ≫ LQ f (induced(T).obj e') =
      JQ_hom ((totalStackMorphismRestrictionApp α f e).hom ≫
        (induced(T) ⋙ totalStackMap Q f).map k) ≫ LQ f (induced(T).obj e') := by
    have stepL : JQ_hom ((totalStackMap P f ⋙ induced(U)).map k ≫
          (totalStackMorphismRestrictionApp α f e').hom) ≫ LQ f (induced(T).obj e') =
        (Pseudofunctor.CoGrothendieck.map α).map (LP f e ≫ JP_hom k) := by
      rw [JQ_comp, Category.assoc, J_app_e']
      simp only [Functor.comp_map]
      rw [J_induced, ← CategoryTheory.Functor.map_comp, JP_mapHom]
    have stepR : JQ_hom ((totalStackMorphismRestrictionApp α f e).hom ≫
          (induced(T) ⋙ totalStackMap Q f).map k) ≫ LQ f (induced(T).obj e') =
        (Pseudofunctor.CoGrothendieck.map α).map (LP f e ≫ JP_hom k) := by
      rw [JQ_comp]
      simp only [Functor.comp_map]
      rw [Category.assoc, JQ_mapHom, ← Category.assoc, J_app_e, J_induced,
        ← CategoryTheory.Functor.map_comp]
    exact stepL.trans stepR.symm
  have H : (totalStackMap P f ⋙ induced(U)).map k ≫
        (totalStackMorphismRestrictionApp α f e').hom =
      (totalStackMorphismRestrictionApp α f e).hom ≫
        (induced(T) ⋙ totalStackMap Q f).map k :=
    cancel_LQ f (induced(T).obj e') Htotal
  have hproof : hbase = congrArg Pseudofunctor.CoGrothendieck.Hom.base H := Subsingleton.elim _ _
  cases hproof
  exact Pseudofunctor.CoGrothendieck.Hom.congr H

end HodgeAtoms.Stack
