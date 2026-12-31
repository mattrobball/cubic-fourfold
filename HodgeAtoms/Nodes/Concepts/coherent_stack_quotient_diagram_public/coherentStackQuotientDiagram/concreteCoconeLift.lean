module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientTransport
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.locallyDiscrete_pseudofunctor_ext
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.functorToPseudofunctor_comp_mapId_hom
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.functorToPseudofunctor_comp_mapComp_hom
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u v w

/-- Precomposition of a category-valued pseudofunctor with two functors is associative. -/
theorem toPseudofunctor_comp_comp_eq {C D E : Type*} [Category C] [Category D] [Category E]
    (F₁ : C ⥤ D) (F₂ : D ⥤ E) (P : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}) :
    (F₁.toPseudofunctor.comp (F₂.toPseudofunctor.comp P)) =
      (F₁ ⋙ F₂).toPseudofunctor.comp P := by
  refine HodgeAtoms.locallyDiscrete_pseudofunctor_ext (funext fun _ => rfl) (fun _ => HEq.rfl)
    (fun a => ?_) (fun f g => ?_)
  · exact heq_of_eq (congrArg Iso.hom (Pseudofunctor.toPseudofunctor_comp_comp_mapId F₁ F₂ P a).symm)
  · exact heq_of_eq (congrArg Iso.hom (Pseudofunctor.toPseudofunctor_comp_comp_mapComp F₁ F₂ P f g).symm)

/-- The inverse identity comparison of `(unopUnop C).toPseudofunctor.comp Q` agrees with that
of `Q`. -/
theorem unopUnop_comp_mapId_inv_app {C : Type*} [Category C]
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) (a : Cᵒᵖ) (x : Q.obj ⟨a.unop⟩) :
    (((unopUnop C).toPseudofunctor.comp Q).mapId ⟨op a⟩).inv.toNatTrans.app x =
      (Q.mapId ⟨a.unop⟩).inv.toNatTrans.app x := by
  have hhom : (((unopUnop C).toPseudofunctor.comp Q).mapId ⟨op a⟩).hom = (Q.mapId ⟨a.unop⟩).hom := by
    rw [HodgeAtoms.functorToPseudofunctor_comp_mapId_hom]
    simp
  have hiso : ((unopUnop C).toPseudofunctor.comp Q).mapId ⟨op a⟩ = Q.mapId ⟨a.unop⟩ :=
    Iso.ext hhom
  exact congrArg (fun e => e.inv.toNatTrans.app x) hiso

/-- The inverse composition comparison of `(unopUnop C).toPseudofunctor.comp Q` agrees with
that of `Q`. -/
theorem unopUnop_comp_mapComp_inv_app {C : Type*} [Category C]
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) {a b c : Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : Q.obj ⟨c.unop⟩) :
    (((unopUnop C).toPseudofunctor.comp Q).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app x =
      (Q.mapComp g.unop.toLoc f.unop.toLoc).inv.toNatTrans.app x := by
  have hhom : (((unopUnop C).toPseudofunctor.comp Q).mapComp g.op.toLoc f.op.toLoc).hom =
      (Q.mapComp g.unop.toLoc f.unop.toLoc).hom := by
    rw [HodgeAtoms.functorToPseudofunctor_comp_mapComp_hom]
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  have hiso : ((unopUnop C).toPseudofunctor.comp Q).mapComp g.op.toLoc f.op.toLoc =
      Q.mapComp g.unop.toLoc f.unop.toLoc :=
    Iso.ext hhom
  exact congrArg (fun e => e.inv.toNatTrans.app x) hiso

/-- Reversing arrows and inverting fibres gives a functor from the CoGrothendieck category of
`(unopUnop C).toPseudofunctor.comp Q` to the opposite of `Q.Grothendieck`. -/
def actionCoGrothendieckReversal {C : Type*} [Category C]
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩)) :
    ((unopUnop C).toPseudofunctor.comp Q).CoGrothendieck ⥤ Q.Grothendieckᵒᵖ where
  obj x := op ⟨x.base.unop, x.fiber⟩
  map {x y} f := Quiver.Hom.op (⟨f.base.unop, groupoidInv (hQ x.base.unop) f.fiber⟩ :
    (⟨y.base.unop, y.fiber⟩ : Q.Grothendieck) ⟶ ⟨x.base.unop, x.fiber⟩)
  map_id x := by
    apply Quiver.Hom.unop_inj
    refine grothHom_ext rfl ?_
    refine heq_of_eq ?_
    change groupoidInv (hQ x.base.unop)
        ((((unopUnop C).toPseudofunctor.comp Q).mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber) =
      (Q.mapId ⟨x.base.unop⟩).hom.toNatTrans.app x.fiber
    rw [unopUnop_comp_mapId_inv_app]
    exact groupoidInv_catHom (hQ x.base.unop) (Q.mapId ⟨x.base.unop⟩).symm x.fiber
  map_comp {x y z} f g := by
    apply Quiver.Hom.unop_inj
    refine grothHom_ext rfl ?_
    refine heq_of_eq ?_
    change groupoidInv (hQ x.base.unop)
        (f.fiber ≫ (Q.map f.base.unop.toLoc).toFunctor.map g.fiber ≫
          (((unopUnop C).toPseudofunctor.comp Q).mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app z.fiber) =
      (Q.mapComp g.base.unop.toLoc f.base.unop.toLoc).hom.toNatTrans.app z.fiber ≫
        (Q.map f.base.unop.toLoc).toFunctor.map (groupoidInv (hQ y.base.unop) g.fiber) ≫
        groupoidInv (hQ x.base.unop) f.fiber
    rw [unopUnop_comp_mapComp_inv_app, groupoidInv_comp, groupoidInv_comp,
      groupoidInv_map (hQ y.base.unop) (hQ x.base.unop) (Q.map f.base.unop.toLoc).toFunctor]
    change (groupoidInv (hQ x.base.unop)
        ((Q.mapComp g.base.unop.toLoc f.base.unop.toLoc).symm.hom.toNatTrans.app z.fiber) ≫ _) ≫ _ = _
    rw [groupoidInv_catHom (hQ x.base.unop) (Q.mapComp g.base.unop.toLoc f.base.unop.toLoc).symm z.fiber,
      Category.assoc]
    rfl

/-- The inverse functor from `Q.Grothendieckᵒᵖ` to the CoGrothendieck category of
`(unopUnop C).toPseudofunctor.comp Q`. -/
def actionGrothendieckToCoGrothendieck {C : Type*} [Category C]
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩)) :
    Q.Grothendieckᵒᵖ ⥤ ((unopUnop C).toPseudofunctor.comp Q).CoGrothendieck where
  obj z := ⟨op z.unop.base, z.unop.fiber⟩
  map {z w} f := ⟨f.unop.base.op, groupoidInv (hQ z.unop.base) f.unop.fiber⟩
  map_id z := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change groupoidInv (hQ z.unop.base) ((Q.mapId ⟨z.unop.base⟩).hom.toNatTrans.app z.unop.fiber) =
      (((unopUnop C).toPseudofunctor.comp Q).mapId ⟨op (op z.unop.base)⟩).inv.toNatTrans.app z.unop.fiber ≫
        eqToHom rfl
    rw [unopUnop_comp_mapId_inv_app, eqToHom_refl, Category.comp_id]
    exact groupoidInv_catHom (hQ z.unop.base) (Q.mapId ⟨z.unop.base⟩) z.unop.fiber
  map_comp {z w t} f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change groupoidInv (hQ z.unop.base)
        ((Q.mapComp g.unop.base.toLoc f.unop.base.toLoc).hom.toNatTrans.app t.unop.fiber ≫
          (Q.map f.unop.base.toLoc).toFunctor.map g.unop.fiber ≫ f.unop.fiber) =
      (groupoidInv (hQ z.unop.base) f.unop.fiber ≫
        (Q.map f.unop.base.toLoc).toFunctor.map (groupoidInv (hQ w.unop.base) g.unop.fiber) ≫
        (((unopUnop C).toPseudofunctor.comp Q).mapComp g.unop.base.op.op.toLoc
          f.unop.base.op.op.toLoc).inv.toNatTrans.app t.unop.fiber) ≫ eqToHom rfl
    rw [unopUnop_comp_mapComp_inv_app, eqToHom_refl, Category.comp_id,
      groupoidInv_comp, groupoidInv_comp,
      groupoidInv_map (hQ w.unop.base) (hQ z.unop.base) (Q.map f.unop.base.toLoc).toFunctor,
      groupoidInv_catHom (hQ z.unop.base) (Q.mapComp g.unop.base.toLoc f.unop.base.toLoc) t.unop.fiber,
      Category.assoc]
    rfl

/-- `actionCoGrothendieckReversal` intertwines the CoGrothendieck and opposite Grothendieck
forgetful functors. -/
theorem actionCoGrothendieckReversal_forget {C : Type*} [Category C]
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩)) :
    actionCoGrothendieckReversal Q hQ ⋙ (Pseudofunctor.Grothendieck.forget Q).op =
      Pseudofunctor.CoGrothendieck.forget ((unopUnop C).toPseudofunctor.comp Q) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- `actionGrothendieckToCoGrothendieck` followed by `actionCoGrothendieckReversal` is the
identity functor. -/
theorem actionGrothendieckToCoGrothendieck_comp_reversal {C : Type*} [Category C]
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩)) :
    actionGrothendieckToCoGrothendieck Q hQ ⋙ actionCoGrothendieckReversal Q hQ =
      𝟭 Q.Grothendieckᵒᵖ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {z w} f => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unop_inj
  refine grothHom_ext rfl ?_
  refine heq_of_eq ?_
  change groupoidInv (hQ z.unop.base) (groupoidInv (hQ z.unop.base) f.unop.fiber) = f.unop.fiber
  let _ : IsGroupoid (Q.obj ⟨z.unop.base⟩) := hQ z.unop.base
  exact @IsIso.inv_inv _ _ _ _ f.unop.fiber _

/-- Reversing arrows and inverting fibres gives a contravariant functor from `P.CoGrothendieckᵒᵖ`
to `P.Grothendieck` for any groupoid-valued pseudofunctor `P` on `Cᵒᵖ`. -/
def coGrothendieckReverseFunctor {C : Type*} [Category C]
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (hP : ∀ c : Cᵒᵖ, IsGroupoid (P.obj ⟨c⟩)) :
    P.CoGrothendieckᵒᵖ ⥤ P.Grothendieck where
  obj x := ⟨op x.unop.base, x.unop.fiber⟩
  map {x y} f := ⟨f.unop.base.op, groupoidInv (hP (op y.unop.base)) f.unop.fiber⟩
  map_id x := by
    refine grothHom_ext rfl ?_
    refine heq_of_eq ?_
    exact groupoidInv_catHom (hP (op x.unop.base)) (P.mapId ⟨op x.unop.base⟩).symm x.unop.fiber
  map_comp {x y z} f g := by
    refine grothHom_ext rfl ?_
    refine heq_of_eq ?_
    change groupoidInv (hP (op z.unop.base))
        (g.unop.fiber ≫ (P.map g.unop.base.op.toLoc).toFunctor.map f.unop.fiber ≫
          (P.mapComp f.unop.base.op.toLoc g.unop.base.op.toLoc).symm.hom.toNatTrans.app x.unop.fiber) =
      (P.mapComp f.unop.base.op.toLoc g.unop.base.op.toLoc).hom.toNatTrans.app x.unop.fiber ≫
        (P.map g.unop.base.op.toLoc).toFunctor.map (groupoidInv (hP (op y.unop.base)) f.unop.fiber) ≫
        groupoidInv (hP (op z.unop.base)) g.unop.fiber
    rw [groupoidInv_comp, groupoidInv_comp,
      groupoidInv_map (hP (op y.unop.base)) (hP (op z.unop.base))
        (P.map g.unop.base.op.toLoc).toFunctor,
      groupoidInv_catHom (hP (op z.unop.base))
        (P.mapComp f.unop.base.op.toLoc g.unop.base.op.toLoc).symm x.unop.fiber,
      Category.assoc]
    rfl

/-- Transporting a strong transformation on double-opposite pseudofunctors back to the original
category via `toPseudofunctor_opOp_comp_unopUnop` and `toPseudofunctor_comp_comp_eq`. -/
def transportOpOpStrongTrans {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P) :
    Q ⟶ pF.toPseudofunctor.comp P :=
  let hQ : (opOp C).toPseudofunctor.comp ((unopUnop C).toPseudofunctor.comp Q) = Q :=
    toPseudofunctor_opOp_comp_unopUnop Q
  let hP1 : (unopUnop C).toPseudofunctor.comp (pF.toPseudofunctor.comp P) =
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P :=
    toPseudofunctor_comp_comp_eq (unopUnop C) pF P
  let hP : (opOp C).toPseudofunctor.comp ((pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P) =
      pF.toPseudofunctor.comp P :=
    (congrArg ((opOp C).toPseudofunctor.comp ·) hP1.symm).trans
      (toPseudofunctor_opOp_comp_unopUnop (pF.toPseudofunctor.comp P))
  hQ ▸ hP ▸ ((opOp C).toPseudofunctor.whiskerLeft q')

/-- The component of `transportOpOpStrongTrans` at an object agrees with that of `q'`. -/
theorem transportOpOpStrongTrans_app {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P) (a : C) :
    (transportOpOpStrongTrans pF Q P q').app ⟨a⟩ = q'.app ⟨op (op a)⟩ := by
  have hcast : ∀ {F₁ F₂ G₁ G₂ : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
      (hF : F₁ = F₂) (hG : G₁ = G₂) (α : F₁ ⟶ G₁) (x : LocallyDiscrete C),
      HEq ((hF ▸ hG ▸ α : F₂ ⟶ G₂).app x) (α.app x) := by
    rintro F₁ _ G₁ _ rfl rfl α x
    exact HEq.rfl
  exact eq_of_heq (hcast _ _ ((opOp C).toPseudofunctor.whiskerLeft q') ⟨a⟩)

/-- The naturality isomorphism of `transportOpOpStrongTrans` is heterogeneously equal to that
of `q'`. -/
theorem transportOpOpStrongTrans_naturality_heq {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P) {a b : C} (f : a ⟶ b) :
    HEq ((transportOpOpStrongTrans pF Q P q').naturality f.toLoc) (q'.naturality f.op.op.toLoc) := by
  have hcast : ∀ {F₁ F₂ G₁ G₂ : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
      (hF : F₁ = F₂) (hG : G₁ = G₂) (α : F₁ ⟶ G₁) {x y : LocallyDiscrete C} (m : x ⟶ y),
      HEq ((hF ▸ hG ▸ α : F₂ ⟶ G₂).naturality m) (α.naturality m) := by
    rintro F₁ _ G₁ _ rfl rfl α x y m
    exact HEq.rfl
  exact hcast _ _ ((opOp C).toPseudofunctor.whiskerLeft q') f.toLoc

/-- The object part of `coGrothendieckReverseFunctor` on the lifted precomposition of `q'`. -/
theorem coGrothendieckReverse_precomp_obj {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (hP : ∀ d : Dᵒᵖ, IsGroupoid (P.obj ⟨d⟩))
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P)
    (w : Q.Grothendieck) :
    (coGrothendieckReverseFunctor P hP).obj
      (op ((Pseudofunctor.CoGrothendieck.map q' ⋙
        coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P).obj
        ((actionGrothendieckToCoGrothendieck Q hQ).obj (op w)))) =
      (⟨pF.obj w.base, ((Pseudofunctor.Grothendieck.map
        (transportOpOpStrongTrans pF Q P q')).obj w).fiber⟩ : P.Grothendieck) := by
  change (⟨pF.obj w.base, (q'.app ⟨op (op w.base)⟩).toFunctor.obj w.fiber⟩ : P.Grothendieck) =
    ⟨pF.obj w.base, ((transportOpOpStrongTrans pF Q P q').app ⟨w.base⟩).toFunctor.obj w.fiber⟩
  rw [transportOpOpStrongTrans_app]

/-- Reversing the CoGrothendieck precomposition of `q'` along `actionGrothendieckToCoGrothendieck`
recovers the label-forgetting image of `Grothendieck.map (transportOpOpStrongTrans pF Q P q')`. -/
theorem coGrothendieckReverse_precomp_map {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (hP : ∀ d : Dᵒᵖ, IsGroupoid (P.obj ⟨d⟩))
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P)
    {u v : Q.Grothendieck} (h : u ⟶ v) :
    let K : Cᵒᵖ ⥤ D := pF.op ⋙ unopUnop D
    let qA := transportOpOpStrongTrans pF Q P q'
    let Gq := Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp K P
    let revP := coGrothendieckReverseFunctor P hP
    let revInv := actionGrothendieckToCoGrothendieck Q hQ
    HEq (revP.map (Gq.map (revInv.map h.op)).op)
      ({ base := pF.map h.base,
         fiber := ((Pseudofunctor.Grothendieck.map qA).map h).fiber } :
        (⟨pF.obj u.base, ((Pseudofunctor.Grothendieck.map qA).obj u).fiber⟩ : P.Grothendieck) ⟶
        (⟨pF.obj v.base, ((Pseudofunctor.Grothendieck.map qA).obj v).fiber⟩ : P.Grothendieck)) := by
  intro K qA Gq revP revInv
  have hobj := coGrothendieckReverse_precomp_obj pF Q P hQ hP q'
  have hbase : HEq (revP.map (Gq.map (revInv.map h.op)).op).base (pF.map h.base) := HEq.rfl
  have hfib : HEq (revP.map (Gq.map (revInv.map h.op)).op).fiber
      ((Pseudofunctor.Grothendieck.map qA).map h).fiber := by
    change HEq
      (groupoidInv (hP (pF.obj v.base))
        ((q'.app ⟨op (op v.base)⟩).toFunctor.map (groupoidInv (hQ v.base) h.fiber) ≫
          (q'.naturality h.base.op.op.toLoc).hom.toNatTrans.app u.fiber))
      ((qA.naturality h.base.toLoc).inv.toNatTrans.app u.fiber ≫
        (qA.app ⟨v.base⟩).toFunctor.map h.fiber)
    rw [groupoidInv_comp,
      groupoidInv_map (hQ v.base) (hP (pF.obj v.base)) (q'.app ⟨op (op v.base)⟩).toFunctor,
      groupoidInv_catHom (hP (pF.obj v.base)) (q'.naturality h.base.op.op.toLoc) u.fiber]
    have hinv : groupoidInv (hP (pF.obj v.base))
        (groupoidInv (hP (pF.obj v.base)) ((q'.app ⟨op (op v.base)⟩).toFunctor.map h.fiber)) =
        (q'.app ⟨op (op v.base)⟩).toFunctor.map h.fiber :=
      @IsIso.inv_inv _ _ _ _ ((q'.app ⟨op (op v.base)⟩).toFunctor.map h.fiber)
        ((hP (pF.obj v.base)).all_isIso _)
    rw [hinv]
    have hnat_heq : HEq (q'.naturality h.base.op.op.toLoc) (qA.naturality h.base.toLoc) :=
      (transportOpOpStrongTrans_naturality_heq pF Q P q' h.base).symm
    have happ_v : q'.app ⟨op (op v.base)⟩ = qA.app ⟨v.base⟩ :=
      (transportOpOpStrongTrans_app pF Q P q' v.base).symm
    have happ_u : q'.app ⟨op (op u.base)⟩ = qA.app ⟨u.base⟩ :=
      (transportOpOpStrongTrans_app pF Q P q' u.base).symm
    have aux_heq : ∀ {X Y Z W : Cat.{u, u + 1}} {F₁ : X ⟶ Y} {F₂ : Z ⟶ W}
        {α₁ α₂ : X ⟶ Z} {β₁ β₂ : Y ⟶ W}
        (_ : α₁ = α₂) (_ : β₁ = β₂)
        {n₁ : F₁ ≫ β₁ ≅ α₁ ≫ F₂} {n₂ : F₁ ≫ β₂ ≅ α₂ ≫ F₂}
        (_ : HEq n₁ n₂) {x : X} {y : Y} (m : F₁.toFunctor.obj x ⟶ y),
        HEq (n₁.inv.toNatTrans.app x ≫ β₁.toFunctor.map m)
          (n₂.inv.toNatTrans.app x ≫ β₂.toFunctor.map m) := by
      rintro X Y Z W F₁ F₂ α₁ _ β₁ _ rfl rfl n₁ n₂ hn x y m
      cases eq_of_heq hn
      exact HEq.rfl
    exact aux_heq happ_u happ_v hnat_heq h.fiber
  have grothHom_heq_of_components : ∀ {a₁ a₂ b₁ b₂ : P.Grothendieck} {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂},
      a₁ = a₂ → b₁ = b₂ → HEq f.base g.base → HEq f.fiber g.fiber → HEq f g := by
    rintro a₁ _ b₁ _ f g rfl rfl hb hf
    exact heq_of_eq (grothHom_ext (eq_of_heq hb) hf)
  exact grothHom_heq_of_components (hobj u) (hobj v) hbase hfib

/-- Strictly lift a functor `M : D ⥤ P.CoGrothendieck` along a base comparison
`ζ : M ⋙ forget P ≅ G ⋙ K` to a functor into `(K.op.toPseudofunctor.comp P).CoGrothendieck`
lying strictly over `G`, with a comparison isomorphism whose base is heterogeneously `ζ.inv`. -/
theorem coGrothendieckPrecomp_lift_strict {A B D : Type*} [Category A] [Category B]
    [Category D]
    (K : A ⥤ B) (P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (M : D ⥤ P.CoGrothendieck) (G : D ⥤ A)
    (ζ : M ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ G ⋙ K) :
    ∃ (L : D ⥤ (K.op.toPseudofunctor.comp P).CoGrothendieck)
      (e : L ⋙ coGrothendieckPrecomp K P ≅ M),
      L ⋙ Pseudofunctor.CoGrothendieck.forget (K.op.toPseudofunctor.comp P) = G ∧
      ∀ d : D, HEq (e.hom.app d).base (ζ.inv.app d) := by
  let sObj (d : D) : P.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift (M.obj d).fiber (ζ.inv.app d)
  let sK (d : D) : sObj d ⟶ M.obj d :=
    Pseudofunctor.CoGrothendieck.cartesianLift (M.obj d).fiber (ζ.inv.app d)
  have hsIso (d : D) : IsIso (sK d) := by
    have : Functor.IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget P)
        (ζ.inv.app d) (sK d) :=
      Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
        (M.obj d).fiber (ζ.inv.app d)
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget P) (ζ.inv.app d) (sK d)
  let sIso (d : D) : sObj d ≅ M.obj d := @asIso _ _ _ _ (sK d) (hsIso d)
  let M' : D ⥤ P.CoGrothendieck := M.copyObj sObj (fun d => (sIso d).symm)
  have hsInvBase (d : D) : ((sIso d).inv).base = ζ.hom.app d := by
    have h1 : (sK d).base ≫ ((sIso d).inv).base = 𝟙 (K.obj (G.obj d)) := by
      have h := congrArg (Pseudofunctor.CoGrothendieck.forget P).map (sIso d).hom_inv_id
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
      exact h
    change ζ.inv.app d ≫ ((sIso d).inv).base = 𝟙 (K.obj (G.obj d)) at h1
    exact ((Iso.inv_comp_eq (ζ.app d)).mp h1).trans (Category.comp_id _)
  have hM'_base {d d' : D} (u : d ⟶ d') : (M'.map u).base = K.map (G.map u) := by
    change (sK d).base ≫ (M.map u).base ≫ ((sIso d').inv).base = K.map (G.map u)
    rw [hsInvBase d']
    change ζ.inv.app d ≫ (M ⋙ Pseudofunctor.CoGrothendieck.forget P).map u ≫ ζ.hom.app d' =
      (G ⋙ K).map u
    rw [← Category.assoc, ← ζ.inv.naturality u, Category.assoc]
    rw [Iso.inv_hom_id_app, Category.comp_id]
  have hpre_inj : ∀ {x y : (K.op.toPseudofunctor.comp P).CoGrothendieck} {f g : x ⟶ y},
      f.base = g.base →
      (coGrothendieckPrecomp K P).map f = (coGrothendieckPrecomp K P).map g →
      f = g := by
    intro x y f g hb hfg
    refine Pseudofunctor.CoGrothendieck.Hom.ext f g hb ?_
    have hfib : HEq f.fiber g.fiber := by
      cases f; cases g; dsimp only at hb; subst hb
      rw [coGrothendieckPrecomp_map, coGrothendieckPrecomp_map] at hfg
      injection hfg with _ hf
      exact heq_of_eq hf
    exact eq_comp_eqToHom_of_heq hfib _
  let objL (d : D) : (K.op.toPseudofunctor.comp P).CoGrothendieck := ⟨G.obj d, (M'.obj d).fiber⟩
  let mapL {d d' : D} (u : d ⟶ d') : objL d ⟶ objL d' :=
    ⟨G.map u, (M'.map u).fiber ≫ eqToHom (by rw [hM'_base u]; rfl)⟩
  have hpre_mapL : ∀ {d d' : D} (u : d ⟶ d'),
      (coGrothendieckPrecomp K P).map (mapL u) = M'.map u := by
    intro d d' u
    rw [coGrothendieckPrecomp_map]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (hM'_base u).symm ?_
    rfl
  let L : D ⥤ (K.op.toPseudofunctor.comp P).CoGrothendieck :=
    { obj := objL
      map := fun u => mapL u
      map_id := fun d => hpre_inj (G.map_id d)
        ((hpre_mapL (𝟙 d)).trans ((M'.map_id d).trans
          ((coGrothendieckPrecomp K P).map_id (objL d)).symm))
      map_comp := fun u v => hpre_inj (G.map_comp u v)
        ((hpre_mapL (u ≫ v)).trans ((M'.map_comp u v).trans
          (by rw [← hpre_mapL u, ← hpre_mapL v, (coGrothendieckPrecomp K P).map_comp]))) }
  let e : L ⋙ coGrothendieckPrecomp K P ≅ M :=
    NatIso.ofComponents (fun d => sIso d) (fun {d d'} u => by
      change (coGrothendieckPrecomp K P).map (mapL u) ≫ (sIso d').hom = (sIso d).hom ≫ M.map u
      rw [hpre_mapL u]
      change ((sIso d).hom ≫ M.map u ≫ (sIso d').inv) ≫ (sIso d').hom = (sIso d).hom ≫ M.map u
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact ⟨L, e, rfl, fun _ => HEq.rfl⟩

/-- Abstract chart lifting: lift a functor `Φ : Q.Grothendieckᵒᵖ ⥤ E` over an equivalence
`equiv : P.CoGrothendieck ≌ E` compatible with projections to a strong transformation `q'`
together with a total comparison isomorphism `θ` lying over equality transports in `D`. -/
theorem exists_cocone_lift_abstract {C D : Type*} [Category C] [Category D]
    {E : Type*} [Category E]
    (proj : E ⥤ D)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : Dᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (equiv : P.CoGrothendieck ≌ E)
    (hequiv : equiv.functor ⋙ proj = Pseudofunctor.CoGrothendieck.forget P)
    (pF : C ⥤ Dᵒᵖ)
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (hproj : Φ ⋙ proj = (Pseudofunctor.Grothendieck.forget Q ⋙ pF).op ⋙ unopUnop D) :
    let K : Cᵒᵖ ⥤ D := pF.op ⋙ unopUnop D
    let A' := (unopUnop C).toPseudofunctor.comp Q
    let H' := K.op.toPseudofunctor.comp P
    let rev := actionCoGrothendieckReversal Q hQ
    ∃ (q' : A' ⟶ H')
      (θ : (Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp K P) ⋙
        equiv.functor ≅ rev ⋙ Φ),
      ∀ x : A'.CoGrothendieck,
        ∃ h : proj.obj (equiv.functor.obj ((Pseudofunctor.CoGrothendieck.map q' ⋙
          coGrothendieckPrecomp K P).obj x)) = proj.obj (Φ.obj (rev.obj x)),
        proj.map (θ.hom.app x) = eqToHom h := by
  intro K A' H' rev
  let M : A'.CoGrothendieck ⥤ P.CoGrothendieck := rev ⋙ Φ ⋙ equiv.inverse
  have hMproj : M ⋙ Pseudofunctor.CoGrothendieck.forget P =
      (rev ⋙ Φ) ⋙ (equiv.inverse ⋙ equiv.functor) ⋙ proj := by
    rw [← hequiv]
    rfl
  have hΦproj : (rev ⋙ Φ) ⋙ proj = Pseudofunctor.CoGrothendieck.forget A' ⋙ K := by
    calc (rev ⋙ Φ) ⋙ proj = rev ⋙ (Φ ⋙ proj) := rfl
      _ = rev ⋙ (Pseudofunctor.Grothendieck.forget Q ⋙ pF).op ⋙ unopUnop D := by rw [hproj]
      _ = (rev ⋙ (Pseudofunctor.Grothendieck.forget Q).op) ⋙ K := rfl
      _ = Pseudofunctor.CoGrothendieck.forget A' ⋙ K := by
        rw [actionCoGrothendieckReversal_forget]
  let ζ : M ⋙ Pseudofunctor.CoGrothendieck.forget P ≅
      Pseudofunctor.CoGrothendieck.forget A' ⋙ K :=
    eqToIso hMproj ≪≫
      Functor.isoWhiskerLeft (rev ⋙ Φ) (Functor.isoWhiskerRight equiv.counitIso proj) ≪≫
      eqToIso hΦproj
  obtain ⟨L_fun, e_lift, hL_proj, he_lift_base⟩ :=
    coGrothendieckPrecomp_lift_strict K P M (Pseudofunctor.CoGrothendieck.forget A') ζ
  have hH' : ∀ U : (Cᵒᵖ)ᵒᵖ, IsGroupoid (H'.obj ⟨U⟩) := fun U => hP (K.op.obj U)
  obtain ⟨q', e_q, he_q⟩ :=
    HodgeAtoms.strongTrans_of_fibredFunctor hH' L_fun (eqToIso hL_proj)
  let e_total : Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp K P ≅ M :=
    Functor.isoWhiskerRight e_q (coGrothendieckPrecomp K P) ≪≫ e_lift
  let θ : (Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp K P) ⋙
      equiv.functor ≅ rev ⋙ Φ :=
    Functor.isoWhiskerRight e_total equiv.functor ≪≫
      Functor.isoWhiskerLeft (rev ⋙ Φ) equiv.counitIso
  refine ⟨q', θ, fun x => ?_⟩
  have hq_base : (e_q.hom.app x).base = eqToHom (Functor.congr_obj hL_proj x).symm := by
    have h1 := he_q x
    change (e_q.hom.app x).base ≫ (eqToIso hL_proj).hom.app x = 𝟙 x.base at h1
    rw [eqToIso_hom_app_eqToHom hL_proj x] at h1
    have h2 := congrArg (· ≫ eqToHom (Functor.congr_obj hL_proj x).symm) h1
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
    exact h2.trans (Category.id_comp _)
  have htot_base : (e_total.hom.app x).base =
      eqToHom (congrArg K.obj (Functor.congr_obj hL_proj x).symm) ≫
        eqToHom (congrArg K.obj (Functor.congr_obj hL_proj x)) ≫ ζ.inv.app x := by
    have he_lift_eq : (e_lift.hom.app x).base =
        eqToHom (congrArg K.obj (Functor.congr_obj hL_proj x)) ≫ ζ.inv.app x := by
      have aux : ∀ {X₁ X₂ Y : D} {f : X₁ ⟶ Y} {g : X₂ ⟶ Y} (hX : X₁ = X₂),
          HEq f g → f = eqToHom hX ≫ g := by
        rintro X₁ _ Y f g rfl hfg
        rw [eqToHom_refl, Category.id_comp]
        exact eq_of_heq hfg
      exact aux (congrArg K.obj (Functor.congr_obj hL_proj x)) (he_lift_base x)
    change K.map (e_q.hom.app x).base ≫ (e_lift.hom.app x).base = _
    rw [hq_base, eqToHom_map, he_lift_eq]
  have htot_base' : (e_total.hom.app x).base = ζ.inv.app x := by
    rw [htot_base, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hcounit : proj.map (equiv.counitIso.hom.app (Φ.obj (rev.obj x))) =
      eqToHom (Functor.congr_obj hequiv (M.obj x)) ≫ ζ.hom.app x ≫
        eqToHom (Functor.congr_obj hΦproj x).symm := by
    have h1 : ζ.hom.app x =
        eqToHom (Functor.congr_obj hMproj x) ≫
          proj.map (equiv.counitIso.hom.app (Φ.obj (rev.obj x))) ≫
          eqToHom (Functor.congr_obj hΦproj x) := by
      change (eqToIso hMproj).hom.app x ≫
          proj.map (equiv.counitIso.hom.app (Φ.obj (rev.obj x))) ≫
          (eqToIso hΦproj).hom.app x = _
      rw [eqToIso_hom_app_eqToHom hMproj x, eqToIso_hom_app_eqToHom hΦproj x]
    rw [h1, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hmap1 : proj.map (equiv.functor.map (e_total.hom.app x)) =
      eqToHom (Functor.congr_obj hequiv _) ≫ (e_total.hom.app x).base ≫
        eqToHom (Functor.congr_obj hequiv (M.obj x)).symm :=
    Functor.congr_hom hequiv (e_total.hom.app x)
  have hθ : proj.map (θ.hom.app x) =
      proj.map (equiv.functor.map (e_total.hom.app x)) ≫
        proj.map (equiv.counitIso.hom.app (Φ.obj (rev.obj x))) :=
    proj.map_comp _ _
  rw [hθ, hmap1, hcounit, htot_base']
  refine ⟨(Functor.congr_obj hequiv _).trans (Functor.congr_obj hΦproj x).symm, ?_⟩
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [Iso.inv_hom_id_app_assoc, eqToHom_trans]

/-- Object image in `P.Grothendieck` of an object in `Q.Grothendieck` under a strong
transformation `c : Q ⟶ pF.toPseudofunctor.comp P`. -/
def grothMapForgetObj {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : Q ⟶ pF.toPseudofunctor.comp P)
    (u : Q.Grothendieck) : P.Grothendieck :=
  ⟨pF.obj u.base, ((Pseudofunctor.Grothendieck.map c).obj u).fiber⟩

/-- Morphism image in `P.Grothendieck` of a morphism in `Q.Grothendieck` under a strong
transformation `c : Q ⟶ pF.toPseudofunctor.comp P`. -/
def grothMapForget {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : Q ⟶ pF.toPseudofunctor.comp P)
    {u₁ u₂ : Q.Grothendieck} (h : u₁ ⟶ u₂) :
    grothMapForgetObj pF Q P c u₁ ⟶ grothMapForgetObj pF Q P c u₂ :=
  { base := pF.map h.base,
    fiber := ((Pseudofunctor.Grothendieck.map c).map h).fiber }

/-- Unfolding formula for `grothMapForgetObj`. -/
theorem grothMapForgetObj_eq {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : Q ⟶ pF.toPseudofunctor.comp P)
    (u : Q.Grothendieck) :
    grothMapForgetObj pF Q P c u =
      ⟨pF.obj u.base, ((Pseudofunctor.Grothendieck.map c).obj u).fiber⟩ := by
  rfl

/-- Base morphism formula for `grothMapForget`. -/
theorem grothMapForget_base_heq {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : Q ⟶ pF.toPseudofunctor.comp P)
    {u₁ u₂ : Q.Grothendieck} (h : u₁ ⟶ u₂) :
    HEq (grothMapForget pF Q P c h).base (pF.map h.base) := by
  exact HEq.rfl

/-- Fibre morphism formula for `grothMapForget`. -/
theorem grothMapForget_fiber_heq {C D : Type*} [Category C] [Category D]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : Q ⟶ pF.toPseudofunctor.comp P)
    {u₁ u₂ : Q.Grothendieck} (h : u₁ ⟶ u₂) :
    HEq (grothMapForget pF Q P c h).fiber ((Pseudofunctor.Grothendieck.map c).map h).fiber := by
  exact HEq.rfl

/-- The reversed evaluation arrow in `P.Grothendieck` obtained by pulling back `θ.hom.app x ≫ b`
along `equiv.functor`, reversing it via `coGrothendieckReverseFunctor`, and identifying the target
with the Grothendieck image of `transportOpOpStrongTrans`. -/
def coconeEvalArrow {C D E : Type*} [Category C] [Category D] [Category E]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (hP : ∀ d : Dᵒᵖ, IsGroupoid (P.obj ⟨d⟩))
    (equiv : P.CoGrothendieck ≌ E)
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P)
    (θ : (Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P) ⋙
      equiv.functor ≅ actionCoGrothendieckReversal Q hQ ⋙ Φ)
    (t : P.CoGrothendieck) (u : Q.Grothendieck)
    (b : Φ.obj (op u) ⟶ equiv.functor.obj t) :
    (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
      ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck) ⟶
    grothMapForgetObj pF Q P (transportOpOpStrongTrans pF Q P q') u :=
  let revInv := actionGrothendieckToCoGrothendieck Q hQ
  let revP := coGrothendieckReverseFunctor P hP
  let w := equiv.functor.preimage (θ.hom.app (revInv.obj (op u)) ≫ b)
  revP.map w.op ≫ eqToHom (coGrothendieckReverse_precomp_obj pF Q P hQ hP q' u)

/-- Base morphism compatibility for `coconeEvalArrow`. -/
theorem coconeEvalArrow_base_heq {C D E : Type*} [Category C] [Category D] [Category E]
    (proj : E ⥤ D)
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (hP : ∀ d : Dᵒᵖ, IsGroupoid (P.obj ⟨d⟩))
    (equiv : P.CoGrothendieck ≌ E)
    (hequiv : equiv.functor ⋙ proj = Pseudofunctor.CoGrothendieck.forget P)
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P)
    (θ : (Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P) ⋙
      equiv.functor ≅ actionCoGrothendieckReversal Q hQ ⋙ Φ)
    (hθ_base : ∀ x, ∃ h : proj.obj (equiv.functor.obj ((Pseudofunctor.CoGrothendieck.map q' ⋙
        coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P).obj x)) =
        proj.obj (Φ.obj ((actionCoGrothendieckReversal Q hQ).obj x)),
      proj.map (θ.hom.app x) = eqToHom h)
    (t : P.CoGrothendieck) (u : Q.Grothendieck)
    (b : Φ.obj (op u) ⟶ equiv.functor.obj t)
    {X₀ : D} (hX : (pF.obj u.base).unop = X₀)
    (g : X₀ ⟶ proj.obj (equiv.functor.obj t))
    (hg : HEq (proj.map b) g) :
    HEq (coconeEvalArrow pF Q P hQ hP equiv Φ q' θ t u b).base
      (g ≫ eqToHom (Functor.congr_obj hequiv t)).op := by
  let revInv := actionGrothendieckToCoGrothendieck Q hQ
  let revP := coGrothendieckReverseFunctor P hP
  let Gq := Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P
  let x := revInv.obj (op u)
  let w : Gq.obj x ⟶ t := equiv.functor.preimage (θ.hom.app x ≫ b)
  have hw : equiv.functor.map w = θ.hom.app x ≫ b := equiv.functor.map_preimage _
  have hproj_w : proj.map (equiv.functor.map w) =
      eqToHom (Functor.congr_obj hequiv (Gq.obj x)) ≫ w.base ≫
        eqToHom (Functor.congr_obj hequiv t).symm :=
    Functor.congr_hom hequiv w
  obtain ⟨hθ_eq, hθ_map⟩ := hθ_base x
  have hmap_w : proj.map (equiv.functor.map w) = eqToHom hθ_eq ≫ proj.map b := by
    rw [hw, proj.map_comp, hθ_map]
  have hw_base : w.base =
      eqToHom ((Functor.congr_obj hequiv (Gq.obj x)).symm.trans hθ_eq) ≫
        proj.map b ≫ eqToHom (Functor.congr_obj hequiv t) := by
    have h1 := hproj_w.symm.trans hmap_w
    have h2 := congrArg (fun f =>
      eqToHom (Functor.congr_obj hequiv (Gq.obj x)).symm ≫ f ≫
        eqToHom (Functor.congr_obj hequiv t)) h1
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h2
  have hbase_heq : HEq w.base (g ≫ eqToHom (Functor.congr_obj hequiv t)) := by
    rw [hw_base]
    have hleft : ∀ {A₁ A₂ A₃ Y Z : D} (e₀ : A₁ = A₂) (e : A₁ = A₃)
        {f₁ : A₃ ⟶ Y} {f₂ : A₂ ⟶ Y} (k : Y ⟶ Z),
        HEq f₁ f₂ → HEq (eqToHom e ≫ f₁ ≫ k) (f₂ ≫ k) := by
      rintro A₁ _ _ Y Z rfl rfl f₁ f₂ k hfg
      cases eq_of_heq hfg
      rw [eqToHom_refl, Category.id_comp]
    exact hleft hX _ (eqToHom (Functor.congr_obj hequiv t)) hg
  have hop_heq : ∀ {A₁ A₂ Y : D} {f₁ : A₁ ⟶ Y} {f₂ : A₂ ⟶ Y},
      A₁ = A₂ → HEq f₁ f₂ → HEq f₁.op f₂.op := by
    rintro A₁ _ Y f₁ f₂ rfl hfg
    cases eq_of_heq hfg
    exact HEq.rfl
  have hstrip : ∀ {a b c : P.Grothendieck} (f : a ⟶ b) (e : b = c),
      HEq (f ≫ eqToHom e).base f.base := by
    rintro a b _ f rfl
    rw [eqToHom_refl, Category.comp_id]
  exact (hstrip (revP.map w.op) _).trans (hop_heq hX hbase_heq)

/-- Label-arrow compatibility for `coconeEvalArrow`. -/
theorem coconeEvalArrow_label_compat {C D E : Type*} [Category C] [Category D] [Category E]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (hP : ∀ d : Dᵒᵖ, IsGroupoid (P.obj ⟨d⟩))
    (equiv : P.CoGrothendieck ≌ E)
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P)
    (θ : (Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P) ⋙
      equiv.functor ≅ actionCoGrothendieckReversal Q hQ ⋙ Φ)
    (t : P.CoGrothendieck) {u₁ u₂ : Q.Grothendieck} (h : u₁ ⟶ u₂)
    (b₁ : Φ.obj (op u₁) ⟶ equiv.functor.obj t)
    (b₂ : Φ.obj (op u₂) ⟶ equiv.functor.obj t)
    (hb : Φ.map h.op ≫ b₁ = b₂) :
    coconeEvalArrow pF Q P hQ hP equiv Φ q' θ t u₁ b₁ ≫
      grothMapForget pF Q P (transportOpOpStrongTrans pF Q P q') h =
      coconeEvalArrow pF Q P hQ hP equiv Φ q' θ t u₂ b₂ := by
  let revInv := actionGrothendieckToCoGrothendieck Q hQ
  let revP := coGrothendieckReverseFunctor P hP
  let Gq := Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P
  let w₁ : Gq.obj (revInv.obj (op u₁)) ⟶ t := equiv.functor.preimage (θ.hom.app (revInv.obj (op u₁)) ≫ b₁)
  let w₂ : Gq.obj (revInv.obj (op u₂)) ⟶ t := equiv.functor.preimage (θ.hom.app (revInv.obj (op u₂)) ≫ b₂)
  have hrev_map : (actionCoGrothendieckReversal Q hQ).map (revInv.map h.op) = h.op := by
    have hc := Functor.congr_hom (actionGrothendieckToCoGrothendieck_comp_reversal Q hQ) h.op
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
    exact hc
  have hw_eq : Gq.map (revInv.map h.op) ≫ w₁ = w₂ := by
    apply equiv.functor.map_injective
    rw [equiv.functor.map_comp, equiv.functor.map_preimage, equiv.functor.map_preimage,
      ← Category.assoc]
    have hnat : equiv.functor.map (Gq.map (revInv.map h.op)) ≫ θ.hom.app (revInv.obj (op u₁)) =
        θ.hom.app (revInv.obj (op u₂)) ≫
          Φ.map ((actionCoGrothendieckReversal Q hQ).map (revInv.map h.op)) :=
      θ.hom.naturality (revInv.map h.op)
    rw [hnat, Category.assoc, hrev_map, hb]
  have hrev_w : revP.map w₁.op ≫ revP.map (Gq.map (revInv.map h.op)).op = revP.map w₂.op := by
    rw [← revP.map_comp]
    exact congrArg (fun f => revP.map f.op) hw_eq
  have hcomp_heq : ∀ {a b b' c c' : P.Grothendieck}
      (f : a ⟶ b) (g : b ⟶ c) (g' : b' ⟶ c') (f' : a ⟶ c)
      (eb : b = b') (ec : c = c'),
      f ≫ g = f' → HEq g g' →
      (f ≫ eqToHom eb) ≫ g' = f' ≫ eqToHom ec := by
    rintro a b _ c _ f g g' f' rfl rfl hfg hgg'
    cases eq_of_heq hgg'
    simpa only [eqToHom_refl, Category.comp_id] using hfg
  exact hcomp_heq (revP.map w₁.op) (revP.map (Gq.map (revInv.map h.op)).op) _ (revP.map w₂.op)
    (coGrothendieckReverse_precomp_obj pF Q P hQ hP q' u₁)
    (coGrothendieckReverse_precomp_obj pF Q P hQ hP q' u₂)
    hrev_w (coGrothendieckReverse_precomp_map pF Q P hQ hP q' h)

/-- Total-arrow compatibility for `coconeEvalArrow`. -/
theorem coconeEvalArrow_morph_compat {C D E : Type*} [Category C] [Category D] [Category E]
    (pF : C ⥤ Dᵒᵖ) (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (hP : ∀ d : Dᵒᵖ, IsGroupoid (P.obj ⟨d⟩))
    (equiv : P.CoGrothendieck ≌ E)
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P)
    (θ : (Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P) ⋙
      equiv.functor ≅ actionCoGrothendieckReversal Q hQ ⋙ Φ)
    {t t' : P.CoGrothendieck} (m : t ⟶ t')
    {u₁ u₂ : Q.Grothendieck} (v : u₁ ⟶ u₂)
    (b₁ : Φ.obj (op u₁) ⟶ equiv.functor.obj t)
    (b₂ : Φ.obj (op u₂) ⟶ equiv.functor.obj t')
    (hb : Φ.map v.op ≫ b₁ ≫ equiv.functor.map m = b₂) :
    ({ base := ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).base.op,
       fiber := @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).fiber
         ((hP (op t.base)).all_isIso _) } :
      (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').base,
        ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').fiber⟩ : P.Grothendieck) ⟶
      (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck)) ≫
      coconeEvalArrow pF Q P hQ hP equiv Φ q' θ t u₁ b₁ ≫
      grothMapForget pF Q P (transportOpOpStrongTrans pF Q P q') v =
      coconeEvalArrow pF Q P hQ hP equiv Φ q' θ t' u₂ b₂ := by
  let revInv := actionGrothendieckToCoGrothendieck Q hQ
  let revP := coGrothendieckReverseFunctor P hP
  let Gq := Pseudofunctor.CoGrothendieck.map q' ⋙ coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P
  let w₁ : Gq.obj (revInv.obj (op u₁)) ⟶ t := equiv.functor.preimage (θ.hom.app (revInv.obj (op u₁)) ≫ b₁)
  let w₂ : Gq.obj (revInv.obj (op u₂)) ⟶ t' := equiv.functor.preimage (θ.hom.app (revInv.obj (op u₂)) ≫ b₂)
  have hrev_map : (actionCoGrothendieckReversal Q hQ).map (revInv.map v.op) = v.op := by
    have hc := Functor.congr_hom (actionGrothendieckToCoGrothendieck_comp_reversal Q hQ) v.op
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
    exact hc
  have hw_eq : Gq.map (revInv.map v.op) ≫ w₁ ≫ m = w₂ := by
    apply equiv.functor.map_injective
    rw [equiv.functor.map_comp, equiv.functor.map_comp,
      equiv.functor.map_preimage, equiv.functor.map_preimage,
      ← Category.assoc, ← Category.assoc]
    have hnat : equiv.functor.map (Gq.map (revInv.map v.op)) ≫ θ.hom.app (revInv.obj (op u₁)) =
        θ.hom.app (revInv.obj (op u₂)) ≫
          Φ.map ((actionCoGrothendieckReversal Q hQ).map (revInv.map v.op)) :=
      θ.hom.naturality (revInv.map v.op)
    rw [hnat, Category.assoc, Category.assoc, hrev_map, hb]
  have hrev_w : (revP.map m.op ≫ revP.map w₁.op) ≫ revP.map (Gq.map (revInv.map v.op)).op =
      revP.map w₂.op := by
    rw [← revP.map_comp, ← revP.map_comp]
    exact congrArg (fun f => revP.map f.op) hw_eq
  have hrev_m :
      ({ base := ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).base.op,
         fiber := @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).fiber
           ((hP (op t.base)).all_isIso _) } :
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').fiber⟩ : P.Grothendieck) ⟶
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck)) =
      revP.map m.op := by
    have hfib_heq : ∀ {a b : P.CoGrothendieck} {f g : a ⟶ b}, f = g → HEq f.fiber g.fiber := by
      rintro _ _ _ _ rfl
      exact HEq.rfl
    have hfib : ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).fiber = m.fiber :=
      eq_of_heq (hfib_heq (Pseudofunctor.CoGrothendieck.map_id_map m))
    refine grothHom_ext rfl ?_
    exact heq_of_eq (congrArg (groupoidInv (hP (op t.base))) hfib)
  have hcomp_heq : ∀ {a b b' c c' : P.Grothendieck}
      (f : a ⟶ b) (g : b ⟶ c) (g' : b' ⟶ c') (f' : a ⟶ c)
      (eb : b = b') (ec : c = c'),
      f ≫ g = f' → HEq g g' →
      (f ≫ eqToHom eb) ≫ g' = f' ≫ eqToHom ec := by
    rintro a b _ c _ f g g' f' rfl rfl hfg hgg'
    cases eq_of_heq hgg'
    simpa only [eqToHom_refl, Category.comp_id] using hfg
  have hstep := hcomp_heq (revP.map m.op ≫ revP.map w₁.op)
    (revP.map (Gq.map (revInv.map v.op)).op) _ (revP.map w₂.op)
    (coGrothendieckReverse_precomp_obj pF Q P hQ hP q' u₁)
    (coGrothendieckReverse_precomp_obj pF Q P hQ hP q' u₂)
    hrev_w (coGrothendieckReverse_precomp_map pF Q P hQ hP q' v)
  rw [hrev_m]
  dsimp only [coconeEvalArrow, grothMapForget]
  rw [← Category.assoc, ← Category.assoc]
  exact hstep

/-- All-in-one abstract cocone existence and evaluation-arrow witness: given an equivalence
`equiv : P.CoGrothendieck ≌ E` over `D`, a chart functor `Φ : Q.Grothendieckᵒᵖ ⥤ E` over `D`,
and abstract label categories with natural chart morphisms `b`, produce a strong transformation
`c : Q ⟶ pF.toPseudofunctor.comp P` and a family of evaluation arrows in `P.Grothendieck`
satisfying the base, label-arrow and total-arrow compatibility laws. -/
theorem exists_coconeEvalArrow_all {C D E : Type*} [Category C] [Category D] [Category E]
    (proj : E ⥤ D)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : Dᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (equiv : P.CoGrothendieck ≌ E)
    (hequiv : equiv.functor ⋙ proj = Pseudofunctor.CoGrothendieck.forget P)
    (pF : C ⥤ Dᵒᵖ)
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (hproj : Φ ⋙ proj = (Pseudofunctor.Grothendieck.forget Q ⋙ pF).op ⋙ unopUnop D)
    (L : E → Type*) [∀ y : E, Category (L y)]
    (u : ∀ y : E, L y → Q.Grothendieck)
    (uMap : ∀ (y : E) {l l' : L y}, (l ⟶ l') → (u y l ⟶ u y l'))
    (pushL : ∀ {y y' : E}, (y ⟶ y') → L y → L y')
    (vMap : ∀ {y y' : E} (m : y ⟶ y') (l : L y), u y l ⟶ u y' (pushL m l))
    (b : ∀ (y : E) (l : L y), Φ.obj (op (u y l)) ⟶ y)
    (X₀ : ∀ y : E, L y → D)
    (hX : ∀ (y : E) (l : L y), (pF.obj (u y l).base).unop = X₀ y l)
    (g : ∀ (y : E) (l : L y), X₀ y l ⟶ proj.obj y)
    (hb_base : ∀ (y : E) (l : L y), HEq (proj.map (b y l)) (g y l))
    (hnat_label : ∀ (y : E) {l l' : L y} (a : l ⟶ l'), Φ.map (uMap y a).op ≫ b y l = b y l')
    (hnat_morph : ∀ {y y' : E} (m : y ⟶ y') (l : L y),
      Φ.map (vMap m l).op ≫ b y l ≫ m = b y' (pushL m l)) :
    ∃ (c : Q ⟶ pF.toPseudofunctor.comp P)
      (arr : ∀ (t : P.CoGrothendieck) (l : L (equiv.functor.obj t)),
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck) ⟶
        grothMapForgetObj pF Q P c (u (equiv.functor.obj t) l)),
      (∀ t l, HEq (arr t l).base
        (g (equiv.functor.obj t) l ≫ eqToHom (Functor.congr_obj hequiv t)).op) ∧
      (∀ t {l l' : L (equiv.functor.obj t)} (a : l ⟶ l'),
        arr t l ≫ grothMapForget pF Q P c (uMap (equiv.functor.obj t) a) = arr t l') ∧
      (∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L (equiv.functor.obj t)),
        ({ base := ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).base.op,
           fiber := @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).fiber
             ((hP (op t.base)).all_isIso _) } :
          (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').base,
            ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').fiber⟩ : P.Grothendieck) ⟶
          (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
            ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck)) ≫
          arr t l ≫ grothMapForget pF Q P c (vMap (equiv.functor.map m) l) =
          arr t' (pushL (equiv.functor.map m) l)) := by
  obtain ⟨q', θ, hθ_base⟩ :=
    exists_cocone_lift_abstract proj P hP equiv hequiv pF Q hQ Φ hproj
  refine ⟨transportOpOpStrongTrans pF Q P q',
    fun t l => coconeEvalArrow pF Q P hQ hP equiv Φ q' θ t
      (u (equiv.functor.obj t) l) (b (equiv.functor.obj t) l),
    fun t l => coconeEvalArrow_base_heq proj pF Q P hQ hP equiv hequiv Φ q' θ hθ_base t
      (u (equiv.functor.obj t) l) (b (equiv.functor.obj t) l)
      (hX (equiv.functor.obj t) l) (g (equiv.functor.obj t) l) (hb_base (equiv.functor.obj t) l),
    fun t _ _ a => coconeEvalArrow_label_compat pF Q P hQ hP equiv Φ q' θ t
      (uMap (equiv.functor.obj t) a)
      (b (equiv.functor.obj t) _) (b (equiv.functor.obj t) _)
      (hnat_label (equiv.functor.obj t) a),
    fun {t t'} m l => coconeEvalArrow_morph_compat pF Q P hQ hP equiv Φ q' θ m
      (vMap (equiv.functor.map m) l)
      (b (equiv.functor.obj t) l) (b (equiv.functor.obj t') (pushL (equiv.functor.map m) l))
      (hnat_morph (equiv.functor.map m) l)⟩

end HodgeAtoms.Stack
