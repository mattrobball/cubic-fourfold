module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fiber_pullHom_tail
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fiber_pullHom_fiber

public section

open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

set_option backward.isDefEq.respectTransparency false in
/-- Given a covering sieve, a morphism between the descent-data restrictions of two total-fibre
objects, and a fixed base arrow inducing its base components, transport each local fibre
morphism across the base equality and the canonical pullback comparison. For two sieve arrows
factoring a common arrow, the resulting pullbacks along their lifts to the cartesian lift of the
common base arrow agree. -/
@[blueprint "total_stack_fiber_pullHom_w0"]
theorem total_stack_fiber_pullHom_w0 {C : Type uc} [Category.{vc, uc} C]
    (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S) (hR : R ∈ K S)
    (E E' : (totalStack P).obj ⟨op S⟩)
    (φ : ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E ⟶
      ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E')
    (a : E.base ⟶ E'.base)
    (ha : ∀ f : R.arrows.category,
      (X.map f.obj.hom.op.toLoc).toFunctor.map a = (φ.hom f).base)
    (Yc : X.CoGrothendieck) (q : Yc ⟶ ⟨S, E.base⟩)
    (i₁ i₂ : R.arrows.category)
    (f₁ : Yc ⟶ Pseudofunctor.CoGrothendieck.domainCartesianLift E.base i₁.obj.hom)
    (f₂ : Yc ⟶ Pseudofunctor.CoGrothendieck.domainCartesianLift E.base i₂.obj.hom)
    (hf₁ : f₁ ≫ cartesianLift (F := X) E.base i₁.obj.hom = q)
    (hf₂ : f₂ ≫ cartesianLift (F := X) E.base i₂.obj.hom = q)
    (T : ∀ f : R.arrows.category,
        (P.map ((ι X f.obj.left).map (φ.hom f).base).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber)
          ⟶
          (P.map ((ι X f.obj.left).map
            ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber))
    (hT : ∀ f : R.arrows.category, T f = pbEq (P := P)
        (congrArg (fun u => (ι X f.obj.left).map u) (ha f).symm)
        ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber))
    (I : ∀ f : R.arrows.category,
        (P.map (cartesianLift (F := X) E.base f.obj.hom).op.toLoc).toFunctor.obj
            ((P.map ((ι X S).map a).op.toLoc).toFunctor.obj E'.fiber) ≅
          (P.map ((ι X f.obj.left).map
            ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber))
    (hI : ∀ f : R.arrows.category, I f = (pbComp (cartesianLift (F := X) E.base f.obj.hom) ((ι X S).map a) E'.fiber).symm.trans
        ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber)
          (cartesianLift_comp_ι_map f.obj.hom a))).trans
          (pbComp ((ι X f.obj.left).map
            ((X.map f.obj.hom.op.toLoc).toFunctor.map a))
            (cartesianLift (F := X) E'.base f.obj.hom) E'.fiber)))
    (s : ∀ f : R.arrows.category,
        (P.map (cartesianLift (F := X) E.base f.obj.hom).op.toLoc).toFunctor.obj E.fiber ⟶
        (P.map (cartesianLift (F := X) E.base f.obj.hom).op.toLoc).toFunctor.obj
          ((P.map ((ι X S).map a).op.toLoc).toFunctor.obj E'.fiber))
    (hs : ∀ f : R.arrows.category, s f = (φ.hom f).fiber ≫ (T f ≫ (I f).inv))
    (h : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶ ⟨S, E.base⟩)
    (hh : h = cartesianLift (F := X) E.base q.base)
    (h₁ : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶
      Pseudofunctor.CoGrothendieck.domainCartesianLift E.base i₁.obj.hom)
    (h₂ : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶
      Pseudofunctor.CoGrothendieck.domainCartesianLift E.base i₂.obj.hom)
    (hh1 : Eq (h₁ ≫ cartesianLift (F := X) E.base i₁.obj.hom) h)
    (hh2 : Eq (h₂ ≫ cartesianLift (F := X) E.base i₂.obj.hom) h) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) h₁ h h hh1 hh1 =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) h₂ h h hh2 hh2 := by
  have hJeq : h ≫ (ι X S).map a =
      ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)) ≫
        cartesianLift (F := X) E'.base q.base := by
    rw [hh]
    exact cartesianLift_comp_ι_map q.base a
  have harrow_of : ∀ (f : R.arrows.category)
      (hf : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶
        Pseudofunctor.CoGrothendieck.domainCartesianLift E.base f.obj.hom),
      Eq (hf ≫ cartesianLift (F := X) E.base f.obj.hom) h →
      (hf ≫ (ι X f.obj.left).map (φ.hom f).base) ≫
          cartesianLift (F := X) E'.base f.obj.hom =
        ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)) ≫
          cartesianLift (F := X) E'.base q.base := by
    intro f hf hhf
    calc (hf ≫ (ι X f.obj.left).map (φ.hom f).base) ≫
          cartesianLift (F := X) E'.base f.obj.hom
        = hf ≫ ((ι X f.obj.left).map (φ.hom f).base ≫
            cartesianLift (F := X) E'.base f.obj.hom) := Category.assoc _ _ _
      _ = hf ≫ ((ι X f.obj.left).map ((X.map f.obj.hom.op.toLoc).toFunctor.map a) ≫
            cartesianLift (F := X) E'.base f.obj.hom) := by
          rw [congrArg (fun u => (ι X f.obj.left).map u) (ha f).symm]
      _ = hf ≫ (cartesianLift (F := X) E.base f.obj.hom ≫ (ι X S).map a) := by
          rw [cartesianLift_comp_ι_map f.obj.hom a]
      _ = (hf ≫ cartesianLift (F := X) E.base f.obj.hom) ≫ (ι X S).map a :=
          (Category.assoc _ _ _).symm
      _ = h ≫ (ι X S).map a := by rw [hhf]
      _ = ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)) ≫
            cartesianLift (F := X) E'.base q.base := hJeq
  have harrow1 := harrow_of i₁ h₁ hh1
  have harrow2 := harrow_of i₂ h₂ hh2
  have e1 := total_stack_fiber_pullHom_tail (X := X) (P := P) (R := R) (E := E) (E' := E')
    (φ := φ) (a := a) (ha := ha) (Yc := Yc) (q := q) (T := T) (hT := hT) (I := I) (hI := hI)
    (s := s) (hs := hs) (h := h) (hh := hh) (f := i₁) (hf := h₁) (hhf := hh1)
    (harrow := harrow1) (hJeq := hJeq)
  have e2 := total_stack_fiber_pullHom_tail (X := X) (P := P) (R := R) (E := E) (E' := E')
    (φ := φ) (a := a) (ha := ha) (Yc := Yc) (q := q) (T := T) (hT := hT) (I := I) (hI := hI)
    (s := s) (hs := hs) (h := h) (hh := hh) (f := i₂) (hf := h₂) (hhf := hh2)
    (harrow := harrow2) (hJeq := hJeq)
  have eB := total_stack_fiber_pullHom_fiber (X := X) (P := P) (R := R) (E := E) (E' := E')
    (φ := φ) (a := a) (Yc := Yc) (q := q) (h := h) (hh := hh) (i₁ := i₁) (i₂ := i₂)
    (h₁ := h₁) (h₂ := h₂) (hh1 := hh1) (hh2 := hh2) (harrow1 := harrow1) (harrow2 := harrow2)
  have key : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) h₁ h h hh1 hh1 ≫
        ((pbComp h ((ι X S).map a) E'.fiber).symm.trans
          ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber) hJeq)).trans
            (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
              (cartesianLift (F := X) E'.base q.base) E'.fiber))).hom =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) h₂ h h hh2 hh2 ≫
        ((pbComp h ((ι X S).map a) E'.fiber).symm.trans
          ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber) hJeq)).trans
            (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
              (cartesianLift (F := X) E'.base q.base) E'.fiber))).hom :=
    e1.trans (eB.trans e2.symm)
  have key2 := congrArg (fun ψ => ψ ≫ ((pbComp h ((ι X S).map a) E'.fiber).symm.trans
    ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber) hJeq)).trans
      (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
        (cartesianLift (F := X) E'.base q.base) E'.fiber))).inv) key
  simpa using key2

end HodgeAtoms.Stack
