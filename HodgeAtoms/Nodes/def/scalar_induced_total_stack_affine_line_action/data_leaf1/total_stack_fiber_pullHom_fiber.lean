module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

open CoGrothendieck (domainCartesianLift)
open LocallyDiscreteOpToCat (pullHom)

section
variable {B : Type uc} [Category.{vc} B]
  (F : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v, u})
  {S T U : B} (x : F.obj ⟨op S⟩) (f : T ⟶ S) (s : U ⟶ T) (r : U ⟶ S)
  (hs : s ≫ f = r)

set_option backward.isDefEq.respectTransparency false in
/-- The triangle of cartesian lifts acts on a local morphism by pullback. -/
private theorem triangleLift_comp_pair (y : F.obj ⟨op S⟩)
    (k : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y) :
    ∃ m : domainCartesianLift x r ⟶ domainCartesianLift x f,
      m.base = s ∧ m ≫ cartesianLift x f = cartesianLift x r ∧
      m ≫ (⟨f, k⟩ : domainCartesianLift x f ⟶ (⟨S, y⟩ : F.CoGrothendieck)) =
        (⟨r, pullHom k s r r hs hs⟩ :
          domainCartesianLift x r ⟶ (⟨S, y⟩ : F.CoGrothendieck)) := by
  subst r
  refine ⟨⟨s, (F.mapComp f.op.toLoc s.op.toLoc).hom.toNatTrans.app x⟩, rfl, ?_, ?_⟩
  · refine CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [← Cat.Hom₂.comp_app]
  · refine CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [CoGrothendieck.categoryStruct_comp_fiber, eqToHom_refl, Category.comp_id,
      pullHom, op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]

set_option backward.isDefEq.respectTransparency false in
/-- A map of cartesian lifts over a given triangle has the prescribed compositor. -/
private theorem triangleLift_unique
    (m : domainCartesianLift x r ⟶ domainCartesianLift x f)
    (hb : m.base = s) (hm : m ≫ cartesianLift x f = cartesianLift x r) :
    m = (⟨s, (F.compIso f.op s.op r.op (by rw [← op_comp, hs]) x).hom⟩ :
      domainCartesianLift x r ⟶ domainCartesianLift x f) := by
  obtain ⟨t, k⟩ := m
  change t = s at hb
  subst t
  subst r
  have hk := CoGrothendieck.Hom.congr hm
  have hk' : k ≫ (F.mapComp f.op.toLoc s.op.toLoc).inv.toNatTrans.app x = 𝟙 _ := by
    change k ≫ (F.map s.op.toLoc).toFunctor.map (𝟙 ((F.map f.op.toLoc).toFunctor.obj x)) ≫
        (F.mapComp f.op.toLoc s.op.toLoc).inv.toNatTrans.app x = 𝟙 _ ≫ eqToHom _ at hk
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hk
    simpa using hk
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [compIso_hom, op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp,
    eqToHom_refl, Category.comp_id]
  exact (cancel_mono ((F.mapComp f.op.toLoc s.op.toLoc).inv.toNatTrans.app x)).1
    (hk'.trans (by simp [← Cat.Hom₂.comp_app]))

end

section

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
  {S T U : C} (E : (totalStack P).obj ⟨op S⟩)
  (f : T ⟶ S) (r : U ⟶ S)
  (b : domainCartesianLift E.base r ⟶ domainCartesianLift E.base f)
  (hb : b ≫ cartesianLift E.base f = cartesianLift E.base r)

set_option backward.isDefEq.respectTransparency false in
/-- Comparison carries a triangle of total cartesian lifts to the triangle over its
unique underlying map of cartesian lifts in the base stack. -/
private theorem compare_triangleLift
    (m : domainCartesianLift E r ⟶ domainCartesianLift E f)
    (hm : m.base = b.base) (hc : m ≫ cartesianLift E f = cartesianLift E r) :
    (totalStackComparison P).map m =
      (⟨b, (P.compIso (cartesianLift E.base f).op b.op (cartesianLift E.base r).op
        (by rw [← op_comp, hb]) E.fiber).hom⟩ :
        domainCartesianLift (F := P) E.fiber (cartesianLift E.base r) ⟶
          domainCartesianLift (F := P) E.fiber (cartesianLift E.base f)) := by
  have hcart {V : C} (g : V ⟶ S) :
      (totalStackComparison P).map (cartesianLift E g) =
        cartesianLift (F := P) E.fiber (cartesianLift E.base g) := by
    rw [totalStackComparison_factor]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hfac : (totalStackComparison P).map m ≫
      cartesianLift (F := P) E.fiber (cartesianLift E.base f) =
        cartesianLift (F := P) E.fiber (cartesianLift E.base r) := by
    rw [← hcart, ← hcart, ← Functor.map_comp, hc]
  refine triangleLift_unique P E.fiber (cartesianLift E.base f) b
    (cartesianLift E.base r) hb _ ?_ hfac
  have hproj : ((totalStackComparison P).map m).base.base = b.base := by
    rw [totalStackComparison_factor]
    exact (Category.id_comp m.base).trans hm
  have heq : b.base ≫ f = r := congrArg CoGrothendieck.Hom.base hb
  exact (triangleLift_unique X E.base f b.base r heq _ hproj
    (congrArg CoGrothendieck.Hom.base hfac)).trans
      (triangleLift_unique X E.base f b.base r heq b rfl hb).symm

set_option backward.isDefEq.respectTransparency false in
/-- Compute the arrow obtained by comparing a restricted local morphism and
postcomposing with the cartesian lift of its target. -/
private theorem compare_pullHom_pair (E' : (totalStack P).obj ⟨op S⟩)
    (k : ((totalStack P).map f.op.toLoc).toFunctor.obj E ⟶
      ((totalStack P).map f.op.toLoc).toFunctor.obj E')
    (hs : b.base ≫ f = r) :
    (totalStackComparison P).map
        (⟨r, pullHom (F := totalStack P) (M₁ := E) (M₂ := E') k b.base r r hs hs⟩ :
          domainCartesianLift E r ⟶ (⟨S, E'⟩ : (totalStack P).CoGrothendieck)) =
      (⟨(b ≫ (ι X T).map k.base) ≫ cartesianLift E'.base f,
        (P.compIso (cartesianLift E.base f).op b.op (cartesianLift E.base r).op
          (by rw [← op_comp, hb]) E.fiber).hom ≫
        (P.map b.op.toLoc).toFunctor.map k.fiber ≫
        (P.compIso ((ι X T).map k.base).op b.op (b ≫ (ι X T).map k.base).op
          (by rw [← op_comp])
          ((P.map (cartesianLift E'.base f).op.toLoc).toFunctor.obj E'.fiber)).inv ≫
        (pbComp (b ≫ (ι X T).map k.base) (cartesianLift E'.base f) E'.fiber).inv⟩ :
        domainCartesianLift (F := P) E.fiber (cartesianLift E.base r) ⟶
          (⟨⟨S, E'.base⟩, E'.fiber⟩ : P.CoGrothendieck)) := by
  obtain ⟨m, hm, hc, hk⟩ := triangleLift_comp_pair (totalStack P) E f b.base r hs E' k
  rw [← hk, Functor.map_comp, compare_triangleLift P E f r b hb m hm hc,
    totalStackComparison_factor, ← Category.assoc]
  refine CoGrothendieck.Hom.ext _ _ (CoGrothendieck.categoryStruct_comp_base _ _) ?_
  simp only [CoGrothendieck.categoryStruct_comp_fiber, coGrothendieckPrecomp_map_fiber,
    cartesianLift, Category.assoc, eqToHom_refl,
    Category.comp_id, compIso_inv, op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  erw [CategoryTheory.Functor.map_id]
  exact congrArg (fun z =>
    (P.compIso (cartesianLift E.base f).op b.op (cartesianLift E.base r).op
      (by rw [← op_comp, hb]) E.fiber).hom ≫
    (P.map b.op.toLoc).toFunctor.map k.fiber ≫
    (pbComp b ((ι X T).map k.base)
      ((P.map (cartesianLift E'.base f).op.toLoc).toFunctor.obj E'.fiber)).inv ≫ z)
    (Category.id_comp (pbComp (b ≫ (ι X T).map k.base) (cartesianLift E'.base f) E'.fiber).inv)

end

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the fibre transports of `φ`: for two sieve arrows and their lifts
to the cartesian lift of the common base arrow, the head comparison isomorphism followed
by the pullback of the fibre component of `φ_f` and by the tail transports to the common
target over the domain of the cartesian lift of `q.base` at `E'.base` is independent of
the chosen sieve arrow. This is the fibre content of the compatibility law for `φ` as a
morphism of descent data, transported along the two lifts. -/
@[blueprint "total_stack_fiber_pullHom_fiber"]
theorem total_stack_fiber_pullHom_fiber {C : Type uc} [Category.{vc, uc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (E E' : (totalStack P).obj ⟨op S⟩)
    (φ : ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E ⟶
      ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E')
    (a : E.base ⟶ E'.base)
    (Yc : X.CoGrothendieck) (q : Yc ⟶ ⟨S, E.base⟩)
    (h : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶ ⟨S, E.base⟩)
    (hh : h = cartesianLift (F := X) E.base q.base)
    (i₁ i₂ : R.arrows.category)
    (h₁ : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶
      Pseudofunctor.CoGrothendieck.domainCartesianLift E.base i₁.obj.hom)
    (h₂ : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶
      Pseudofunctor.CoGrothendieck.domainCartesianLift E.base i₂.obj.hom)
    (hh1 : Eq (h₁ ≫ cartesianLift (F := X) E.base i₁.obj.hom) h)
    (hh2 : Eq (h₂ ≫ cartesianLift (F := X) E.base i₂.obj.hom) h)
    (harrow1 : (h₁ ≫ (ι X i₁.obj.left).map (φ.hom i₁).base) ≫
        cartesianLift (F := X) E'.base i₁.obj.hom =
      ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)) ≫
        cartesianLift (F := X) E'.base q.base)
    (harrow2 : (h₂ ≫ (ι X i₂.obj.left).map (φ.hom i₂).base) ≫
        cartesianLift (F := X) E'.base i₂.obj.hom =
      ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)) ≫
        cartesianLift (F := X) E'.base q.base) :
    (P.compIso (cartesianLift (F := X) E.base i₁.obj.hom).op h₁.op h.op
        (by rw [← op_comp, hh1]) E.fiber).hom ≫
      (P.map h₁.op.toLoc).toFunctor.map (φ.hom i₁).fiber ≫
      (P.compIso ((ι X i₁.obj.left).map (φ.hom i₁).base).op h₁.op
          (h₁ ≫ (ι X i₁.obj.left).map (φ.hom i₁).base).op (by rw [← op_comp])
          ((P.map (cartesianLift (F := X) E'.base i₁.obj.hom).op.toLoc).toFunctor.obj
            E'.fiber)).inv ≫
      (pbComp (h₁ ≫ (ι X i₁.obj.left).map (φ.hom i₁).base)
        (cartesianLift (F := X) E'.base i₁.obj.hom) E'.fiber).inv ≫
      pbEq harrow1 E'.fiber ≫
      (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
        (cartesianLift (F := X) E'.base q.base) E'.fiber).hom =
    (P.compIso (cartesianLift (F := X) E.base i₂.obj.hom).op h₂.op h.op
        (by rw [← op_comp, hh2]) E.fiber).hom ≫
      (P.map h₂.op.toLoc).toFunctor.map (φ.hom i₂).fiber ≫
      (P.compIso ((ι X i₂.obj.left).map (φ.hom i₂).base).op h₂.op
          (h₂ ≫ (ι X i₂.obj.left).map (φ.hom i₂).base).op (by rw [← op_comp])
          ((P.map (cartesianLift (F := X) E'.base i₂.obj.hom).op.toLoc).toFunctor.obj
            E'.fiber)).inv ≫
      (pbComp (h₂ ≫ (ι X i₂.obj.left).map (φ.hom i₂).base)
        (cartesianLift (F := X) E'.base i₂.obj.hom) E'.fiber).inv ≫
      pbEq harrow2 E'.fiber ≫
      (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
        (cartesianLift (F := X) E'.base q.base) E'.fiber).hom := by
  subst h
  have hp₁ : h₁.base ≫ i₁.obj.hom = q.base :=
    congrArg CoGrothendieck.Hom.base hh1
  have hp₂ : h₂.base ≫ i₂.obj.hom = q.base :=
    congrArg CoGrothendieck.Hom.base hh2
  have hc : pullHom (F := totalStack P) (M₁ := E) (M₂ := E') (φ.hom i₁) h₁.base q.base q.base hp₁ hp₁ =
      pullHom (F := totalStack P) (M₁ := E) (M₂ := E') (φ.hom i₂) h₂.base q.base q.base hp₂ hp₂ :=
    ((DescentData.subtypeCompatibleHomEquiv (totalStack P)
      (fun f : R.arrows.category => f.obj.hom)).symm φ).property i₁ i₂ (Over.mk q.base)
      (Over.homMk h₁.base hp₁) (Over.homMk h₂.base hp₂)
      (Over.OverMorphism.ext (by simpa using hp₁.trans hp₂.symm))
  have e₁ := compare_pullHom_pair P E i₁.obj.hom q.base h₁ hh1 E' (φ.hom i₁) hp₁
  have e₂ := compare_pullHom_pair P E i₂.obj.hom q.base h₂ hh2 E' (φ.hom i₂) hp₂
  rw [hc] at e₁
  have e := CoGrothendieck.Hom.congr (e₁.symm.trans e₂)
  have he := congrArg (fun z => z ≫ pbEq harrow1 E'.fiber ≫
    (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
      (cartesianLift (F := X) E'.base q.base) E'.fiber).hom) e
  simpa only [Category.assoc, pbEq, eqToHom_trans_assoc] using he

end HodgeAtoms.Stack
