module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction

public import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck (ι cartesianLift)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}

theorem totalStackJObj_base (T : C)
    (e : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)) :
    ((forgetComp Q (ι X T)).obj e).base = (ι X T).obj e.base := rfl

theorem totalStackJObj_fiber (T : C)
    (e : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)) :
    ((forgetComp Q (ι X T)).obj e).fiber = e.fiber := rfl

theorem totalStackJHom_base {T : C}
    {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
    (q : e ⟶ e') : ((forgetComp Q (ι X T)).map q).base = (ι X T).map q.base := rfl

theorem totalStackJHom_fiber {T : C}
    {e e' : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
    (q : e ⟶ e') : ((forgetComp Q (ι X T)).map q).fiber = q.fiber := rfl

set_option backward.isDefEq.respectTransparency false in
theorem totalStackJHom_mapHom {S' S : C} (g : S' ⟶ S)
    {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)}
    (q : e ⟶ e') :
    (forgetComp Q (ι X S')).map (totalStackMapHom Q g q) ≫
      cartesianLift (F := Q) e'.fiber (cartesianLift (F := X) e'.base g) =
    cartesianLift (F := Q) e.fiber (cartesianLift (F := X) e.base g) ≫
    (forgetComp Q (ι X S)).map q := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
    (cartesianLift_comp_ι_map g q.base).symm ?_
  let pp : Q.obj ⟨op ⟨S, e.base⟩⟩ := e.fiber
  let pp' : Q.obj ⟨op ⟨S, e'.base⟩⟩ := e'.fiber
  let qf : pp ⟶ (Q.map ((ι X S).map q.base).op.toLoc).toFunctor.obj pp' := q.fiber
  change ((Q.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
      (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) pp').inv ≫
      pbEq (cartesianLift_comp_ι_map g q.base) pp' ≫
      (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
        (cartesianLift (F := X) e'.base g) pp').hom) ≫
      (Q.map ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base)).op.toLoc).toFunctor.map (𝟙 _) ≫
      (pbComp ((ι X S').map ((X.map g.op.toLoc).toFunctor.map q.base))
        (cartesianLift (F := X) e'.base g) pp').inv =
    (𝟙 _ ≫ (Q.map (cartesianLift (F := X) e.base g).op.toLoc).toFunctor.map qf ≫
      (pbComp (cartesianLift (F := X) e.base g) ((ι X S).map q.base) pp').inv) ≫ eqToHom _
  rw [CategoryTheory.Functor.map_id]
  erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
    Iso.hom_inv_id, CategoryTheory.Category.comp_id, ← CategoryTheory.Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem totalStackJHom_cancel {T S : C} (g : T ⟶ S)
    (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q))
    {a : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
    {p r : a ⟶ (totalStackMap Q g).obj e}
    (h : (forgetComp Q (ι X T)).map p ≫
        cartesianLift (F := Q) e.fiber (cartesianLift (F := X) e.base g) =
      (forgetComp Q (ι X T)).map r ≫
        cartesianLift (F := Q) e.fiber (cartesianLift (F := X) e.base g)) :
    p = r := by
  have hbase' : p.base = r.base := by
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
    rw [CategoryTheory.Functor.map_id, eqToHom_refl, CategoryTheory.Category.comp_id] at hxf
    erw [CategoryTheory.Category.id_comp] at hxf
    exact (cancel_mono (((Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).app _).inv)).mp
      ((cancel_mono (((Cat.Hom.toNatIso (X.mapComp g.op.toLoc (𝟙 T).op.toLoc)).app e.base).inv)).mp hxf)
  cases p with | mk pb pf =>
  cases r with | mk rb rf =>
  dsimp at hbase'
  subst hbase'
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
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp] at hpf
  rw [eqToHom_refl, CategoryTheory.Category.comp_id] at hpf
  have hfeq : pf' = rf' :=
    (cancel_mono (pbComp ((ι X T).map pb) (cartesianLift (F := X) e.base g) pp).inv).mp hpf
  exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk pb) hfeq

end HodgeAtoms.Stack
