module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedTriangle
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}

set_option quotPrecheck false in
local notation "Labels" x:max => SchemeActionLabels G ((torsorTotalSpace G).obj (x).base)
set_option quotPrecheck false in
local notation "push" m:max => schemeActionLabelsMap G ((torsorTotalSpace G).map (m).base)
set_option quotPrecheck false in
local notation "ev" m:max => (Functor.Fiber.fiberInclusion.map (m).fiber)

/-- The evaluation square after transporting a label arrow, in an arbitrary target category. -/
theorem markedEvaluation_square {C D : Type*} [Category* C] [Category* D]
    (Y : C ⥤ D) {l t u k k' : C} (a : l ⟶ t) (d : k ⟶ k')
    (el : l = k) (eu : u = k') (et : t = k')
    (ha : eqToHom el.symm ≫ a ≫ eqToHom et = d)
    {x x' z : D} (i : x ≅ z) (j : x' ≅ Y.obj k') (v : z ⟶ Y.obj k)
    (h : z ⟶ Y.obj k') (hh : v ≫ Y.map d = h)
    (b : x ⟶ Y.obj l) (b' : x' ⟶ Y.obj u)
    (hb : b = i.hom ≫ v ≫ eqToHom (congrArg Y.obj el.symm))
    (hb' : b' = j.hom ≫ eqToHom (congrArg Y.obj eu.symm)) :
    b ≫ Y.map a ≫ eqToHom (congrArg Y.obj (et.trans eu.symm)) =
      (i.hom ≫ h ≫ j.inv) ≫ b' := by
  subst k
  subst u
  subst t
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ha hb hb' ⊢
  subst d
  simp only [hb, hb', ← hh, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The common naturality argument for a label change and for postcomposition
of an evaluation arrow. The chart arrow need only have the prescribed base label
and comparison after evaluation. -/
theorem markedChart_triangle
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x' x y : StackActionQuotientTotal G A}
    (f : x' ⟶ x) (b : x ⟶ y) (b' : x' ⟶ y)
    {l' : Labels x'} (hl' : IsInitial l') {l : Labels x}
    (split : ∃ s : x'.base.base ⟶ ((torsorTotalSpace G).obj x'.base).X,
      s ≫ x'.base.fiber.π = 𝟙 _)
    (a : l ⟶ (push f).obj l') {k k' : Labels y} (d : k ⟶ k')
    (el : (push b).obj l = k) (eu : (push b').obj l' = k')
    (ha : a.base = eqToHom (congrArg Grothendieck.base el) ≫ d.base ≫
      eqToHom (congrArg Grothendieck.base eu).symm)
    {z : A.action.Grothendieck} (i : x.fiber.val.obj l ≅ z)
    (j : x'.fiber.val.obj l' ≅ y.fiber.val.obj k')
    (v : z ⟶ y.fiber.val.obj k) (h : z ⟶ y.fiber.val.obj k')
    (hh : v ≫ y.fiber.val.map d = h)
    (hp : (i.hom ≫ h ≫ j.inv) ≫ (ev f).app l' = x.fiber.val.map a)
    (hb : (ev b).app l = i.hom ≫ v ≫ eqToHom (congrArg y.fiber.val.obj el.symm))
    (hb' : (ev b').app l' = j.hom ≫ eqToHom (congrArg y.fiber.val.obj eu.symm)) :
    f ≫ b = b' := by
  obtain ⟨et, het⟩ := label_transport_conj ((push b).map a) d el
    (show l'.base = k'.base from congrArg Grothendieck.base eu) ha
  obtain ⟨s, hs⟩ := split
  have hbase := torsor_ext_at_initial_label (f ≫ b) b' hl' s hs
    ((quotientTotal_push_comp f b l').symm.trans (et.trans eu.symm))
  exact markedTriangle hF f b b' hbase hl' a _ hp (et.trans eu.symm)
    (markedEvaluation_square y.fiber.val ((push b).map a) d el eu et het i j v h hh
      _ _ hb hb')

/-- The evaluation condition survives postcomposition by a quotient arrow. -/
theorem markedChart_postcomp
    {x y y' : StackActionQuotientTotal G A} (b : x ⟶ y) (m : y ⟶ y')
    {l : Labels x} {k : Labels y} (el : (push b).obj l = k)
    (i : x.fiber.val.obj l ≅ y.fiber.val.obj k)
    (hb : (ev b).app l = i.hom ≫ eqToHom (congrArg y.fiber.val.obj el.symm)) :
    ∃ e : (push (b ≫ m)).obj l = (push m).obj k,
      (ev (b ≫ m)).app l = i.hom ≫ (ev m).app k ≫ eqToHom (congrArg y'.fiber.val.obj e.symm) := by
  subst k
  refine ⟨(quotientTotal_push_comp b m l).symm, ?_⟩
  erw [eqToHom_refl, Category.comp_id] at hb
  erw [quotientTotal_app_comp, hb]
  rfl

/-- Twice transporting an arrow at its two endpoints agrees with direct transport. -/
theorem markedBase_transport {C : Type*} [Category* C] {x y u v r s : C}
    (a : x ⟶ y) (b : u ⟶ v) (d : r ⟶ s)
    (e₁ : x = u) (e₂ : y = v) (e₃ : u = r) (e₄ : v = s)
    (e₅ : x = r) (e₆ : y = s)
    (ha : a = eqToHom e₁ ≫ b ≫ eqToHom e₂.symm)
    (hb : b = eqToHom e₃ ≫ d ≫ eqToHom e₄.symm) :
    a = eqToHom e₅ ≫ d ≫ eqToHom e₆.symm := by
  rw [ha, hb]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Transporting a vertical arrow amounts to transporting the identity. -/
theorem markedBase_vertical {C : Type*} [Category* C] {x y u v r : C}
    (a : x ⟶ y) (b : u ⟶ v) (e₁ : x = u) (e₂ : y = v)
    (e₃ : u = v) (e₄ : x = r) (e₅ : y = r)
    (ha : a = eqToHom e₁ ≫ b ≫ eqToHom e₂.symm) (hb : b = eqToHom e₃) :
    a = eqToHom e₄ ≫ 𝟙 r ≫ eqToHom e₅.symm := by
  rw [ha, hb, Category.id_comp, eqToHom_trans, eqToHom_trans, eqToHom_trans]

section Chart

variable (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
  (l : ∀ z : A.action.Grothendieck, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj (op z)).base))
  (i : ∀ z, (Φ.obj (op z)).fiber.val.obj (l z) ≅ z)
  (initial : ∀ z, IsInitial (l z))
  (split : ∀ z, ∃ s : (Φ.obj (op z)).base.base ⟶
      ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X,
      s ≫ (Φ.obj (op z)).base.fiber.π = 𝟙 _)
  (base : ∀ z, (l z).base = z.base)
  (lift : ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
    ∃ a : l z ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map h.op).base)).obj (l z'),
      a.base = eqToHom (base z) ≫ h.base ≫ eqToHom (base z').symm ∧
      ((i z).hom ≫ h ≫ (i z').inv) ≫ (ev (Φ.map h.op)).app (l z') =
        (Φ.obj (op z)).fiber.val.map a)
  (evalArrow : ∀ (y : StackActionQuotientTotal G A) (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)), Φ.obj (op (y.fiber.val.obj k)) ⟶ y)
  (spec : ∀ y k, ∃ e : (schemeActionLabelsMap G ((torsorTotalSpace G).map (evalArrow y k).base)).obj (l (y.fiber.val.obj k)) = k,
    (ev (evalArrow y k)).app (l (y.fiber.val.obj k)) =
      (i (y.fiber.val.obj k)).hom ≫ eqToHom (congrArg y.fiber.val.obj e.symm))

include hF initial split lift spec

/-- Naturality of marked evaluation under arrows of labelled points. -/
theorem markedChart_evalArrow_nat_label
    (y : StackActionQuotientTotal G A) {k k' : Labels y} (d : k ⟶ k') :
    Φ.map (y.fiber.val.map d).op ≫ evalArrow y k = evalArrow y k' := by
  obtain ⟨a, ha, hp⟩ := lift (y.fiber.val.map d)
  obtain ⟨el, hb⟩ := spec y k
  obtain ⟨eu, hb'⟩ := spec y k'
  refine markedChart_triangle hF (Φ.map (y.fiber.val.map d).op) (evalArrow y k) (evalArrow y k')
    (initial _) (split _) a d el eu ?_ (i _) (i _)
    (𝟙 _) (y.fiber.val.map d) (Category.id_comp _) hp ?_ hb'
  · have hd : (y.fiber.val.map d).base = eqToHom (Functor.congr_obj y.fiber.property k) ≫
        d.base ≫ eqToHom (Functor.congr_obj y.fiber.property k').symm :=
      Functor.congr_hom y.fiber.property d
    have e₁ := congrArg Grothendieck.base el
    have e₂ := congrArg Grothendieck.base eu
    have hb₁ := base (y.fiber.val.obj k)
    have hb₂ := base (y.fiber.val.obj k')
    exact markedBase_transport (x := (l (y.fiber.val.obj k)).base)
      (y := (l (y.fiber.val.obj k')).base) a.base (y.fiber.val.map d).base d.base
      hb₁ hb₂ (Functor.congr_obj y.fiber.property k)
      (Functor.congr_obj y.fiber.property k') e₁ e₂ ha hd
  · erw [Category.id_comp]
    exact hb

end Chart

end HodgeAtoms.Stack
