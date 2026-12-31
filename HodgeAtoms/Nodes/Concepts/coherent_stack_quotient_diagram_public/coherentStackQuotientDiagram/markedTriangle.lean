module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_comp_label
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers

import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton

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

/-- A vertical transformation is determined at an initial label, even after precomposition. -/
theorem equivariantMap_ext_at_initial
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {Q : Mod (Over S) G.X} {x y : CoherentEquivariantMaps G A Q}
    {l : SchemeActionLabels G Q} (hl : IsInitial l)
    {z : A.action.Grothendieck} (p : z ⟶ x.val.obj l) (f g : x ⟶ y)
    (h : p ≫ (Functor.Fiber.fiberInclusion.map f).app l =
      p ≫ (Functor.Fiber.fiberInclusion.map g).app l) : f = g := by
  have hG : ∀ b, IsGroupoid (A.action.obj ⟨b⟩) := action_fiber_isGroupoid A hF
  have hb (k : SchemeActionLabels G Q) :
      ((Functor.Fiber.fiberInclusion.map f).app k).base =
      ((Functor.Fiber.fiberInclusion.map g).app k).base := by
    let e := (Functor.congr_obj x.property k).trans (Functor.congr_obj y.property k).symm
    exact (PointedTorsorFamily.hom_app_base A f k e).trans
      (PointedTorsorFamily.hom_app_base A g k e).symm
  have he := groth_cancel p _ _ (hb l) h
  apply Functor.Fiber.hom_ext
  apply NatTrans.ext
  funext k
  apply groth_cancel (x.val.map (hl.to k)) _ _ (hb k)
  exact ((Functor.Fiber.fiberInclusion.map f).naturality (hl.to k)).trans
    ((congrArg (· ≫ y.val.map (hl.to k)) he).trans
      ((Functor.Fiber.fiberInclusion.map g).naturality (hl.to k)).symm)

/-- Compare two arrows over the same torsor map at one initial label. -/
theorem quotientTotal_ext_at_initial
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x y : StackActionQuotientTotal G A} {l : Labels x} (hl : IsInitial l)
    {z : A.action.Grothendieck} (p : z ⟶ x.fiber.val.obj l)
    (f g : x ⟶ y) (hb : f.base = g.base)
    (e : (push f).obj l = (push g).obj l)
    (h : p ≫ (ev f).app l ≫ eqToHom (congrArg y.fiber.val.obj e) = p ≫ (ev g).app l) :
    f = g := by
  obtain ⟨b, ξ⟩ := f
  obtain ⟨c, ξ₂⟩ := g
  change b = c at hb
  subst c
  erw [eqToHom_refl, Category.comp_id] at h
  have he : ξ = ξ₂ := equivariantMap_ext_at_initial (A := A) hF hl p ξ ξ₂ h
  rw [he]

/-- Pushing a label along a composite agrees with successive pushforwards. -/
theorem quotientTotal_push_comp {x y z : StackActionQuotientTotal G A}
    (f : x ⟶ y) (g : y ⟶ z) (l : Labels x) :
    (push g).obj ((push f).obj l) = (push (f ≫ g)).obj l := by
  change _ = (schemeActionLabelsMap G ((torsorTotalSpace G).map (f.base ≫ g.base))).obj l
  rw [Functor.map_comp, schemeActionLabelsMap_comp_obj]

/-- Evaluate a composite at a labelled point. -/
theorem quotientTotal_app_comp {x y z : StackActionQuotientTotal G A}
    (f : x ⟶ y) (g : y ⟶ z) (l : Labels x) :
    (ev (f ≫ g)).app l = (ev f).app l ≫ (ev g).app ((push f).obj l) ≫
      eqToHom (congrArg z.fiber.val.obj (quotientTotal_push_comp f g l)) :=
  stackActionQuotientTotal_map_comp_label (B := A) (𝟭 _) (𝟭 _) f g l
    (quotientTotal_push_comp f g l)

theorem markedTriangle_algebra {C : Type*} [Category* C] {u v w d j k r : C}
      (P : u ⟶ v) (F : v ⟶ w) (B : w ⟶ d) (D : v ⟶ k) (M : u ⟶ w)
      (N : u ⟶ r) (L : r ⟶ d) (R : v ⟶ j)
      (ed : d = j) (ej : j = k) (ep : P ≫ F = M) (en : M ≫ B = N ≫ L)
      (er : R = F ≫ B ≫ eqToHom ed)
      (eh : N ≫ L ≫ eqToHom (ed.trans ej) = P ≫ D) :
      P ≫ R ≫ eqToHom ej = P ≫ D := by
    rw [er, Category.assoc, Category.assoc, eqToHom_trans, ← Category.assoc P,
      ep, ← Category.assoc, en, Category.assoc]
    exact eh

theorem quotientTotal_app_naturality {x y : StackActionQuotientTotal G A}
    (b : x ⟶ y) {l k : Labels x} (a : l ⟶ k) :
    x.fiber.val.map a ≫ (ev b).app k = (ev b).app l ≫ y.fiber.val.map ((push b).map a) := by
  have nat {Q R : Mod (Over S) G.X} (g : Q ⟶ R)
      (P : CoherentEquivariantMaps G A Q) (T : CoherentEquivariantMaps G A R)
      (φ : P ⟶ (coherentEquivariantMapsPrecomp G A g).obj T)
      {u v : SchemeActionLabels G Q} (m : u ⟶ v) :
      P.val.map m ≫ (Functor.Fiber.fiberInclusion.map φ).app v =
        (Functor.Fiber.fiberInclusion.map φ).app u ≫ T.val.map ((schemeActionLabelsMap G g).map m) :=
    (Functor.Fiber.fiberInclusion.map φ).naturality m
  exact nat ((torsorTotalSpace G).map b.base) x.fiber y.fiber b.fiber a

/-- A triangle in the quotient commutes if its torsor maps agree and the comparison
at the source mark agrees with the action of the transported label arrow. -/
theorem markedTriangle
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x' x y : StackActionQuotientTotal G A}
    (f : x' ⟶ x) (b : x ⟶ y) (b' : x' ⟶ y) (hb : f.base ≫ b.base = b'.base)
    {l' : Labels x'} (hl' : IsInitial l') {l : Labels x}
    (a : l ⟶ (push f).obj l') (p : x.fiber.val.obj l ⟶ x'.fiber.val.obj l')
    (hp : p ≫ (ev f).app l' = x.fiber.val.map a)
    (e : (push b).obj ((push f).obj l') = (push b').obj l')
    (he : (ev b).app l ≫ y.fiber.val.map ((push b).map a) ≫
      eqToHom (congrArg y.fiber.val.obj e) = p ≫ (ev b').app l') :
    f ≫ b = b' := by
  let t := quotientTotal_push_comp f b l'
  refine quotientTotal_ext_at_initial (A := A) hF hl' p (f ≫ b) b' hb (t.symm.trans e) ?_
  exact markedTriangle_algebra (C := A.action.Grothendieck)
    (u := x.fiber.val.obj l) (v := x'.fiber.val.obj l')
    (w := x.fiber.val.obj ((push f).obj l'))
    (d := y.fiber.val.obj ((push b).obj ((push f).obj l')))
    (j := y.fiber.val.obj ((push (f ≫ b)).obj l'))
    (k := y.fiber.val.obj ((push b').obj l')) (r := y.fiber.val.obj ((push b).obj l))
    p ((ev f).app l') ((ev b).app ((push f).obj l')) ((ev b').app l')
    (x.fiber.val.map a) ((ev b).app l) (y.fiber.val.map ((push b).map a))
    ((ev (f ≫ b)).app l') (congrArg y.fiber.val.obj t)
    (congrArg y.fiber.val.obj (t.symm.trans e)) hp (quotientTotal_app_naturality b a)
    (quotientTotal_app_comp f b l') he

/-- A label arrow with prescribed source and base has a unique target and lift. -/
theorem label_target_unique {Q : Mod (Over S) G.X} {l t t' : SchemeActionLabels G Q}
    (a : l ⟶ t) (a' : l ⟶ t') (e : t.base = t'.base)
    (h : a.base ≫ eqToHom e = a'.base) :
    ∃ w : t = t', a ≫ eqToHom w = a' := by
  obtain ⟨b, s⟩ := t
  obtain ⟨b', s'⟩ := t'
  change b = b' at e
  subst b'
  rw [eqToHom_refl, Category.comp_id] at h
  have hs : s = s' := by
    have ha := Discrete.eq_of_hom a.fiber
    have ha' := Discrete.eq_of_hom a'.fiber
    rw [h] at ha
    exact ULift.ext (Discrete.ext (ha.symm.trans ha'))
  subst s'
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact Grothendieck.ext a a' h (HodgeAtoms.uliftDiscrete_hom_subsingleton _ _)

/-- A label arrow over the conjugated base arrow is the transported original arrow. -/
theorem label_transport_conj {Q : Mod (Over S) G.X} {l t l' t' : SchemeActionLabels G Q}
    (a : l ⟶ t) (d : l' ⟶ t') (e : l = l') (r : t.base = t'.base)
    (h : a.base = eqToHom (congrArg Grothendieck.base e) ≫ d.base ≫ eqToHom r.symm) :
    ∃ w : t = t', eqToHom e.symm ≫ a ≫ eqToHom w = d := by
  have hb : (eqToHom e.symm ≫ a).base ≫ eqToHom r = d.base := by
    let P := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u,u})
    change P.map (eqToHom e.symm ≫ a) ≫ eqToHom r = d.base
    rw [P.map_comp, eqToHom_map, show P.map a = a.base from rfl, h]
    change (eqToHom (congrArg Grothendieck.base e.symm) ≫
      eqToHom (congrArg Grothendieck.base e) ≫ d.base ≫ eqToHom r.symm) ≫ eqToHom r = d.base
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  obtain ⟨w, hw⟩ := label_target_unique _ d r hb
  exact ⟨w, (Category.assoc _ _ _).symm.trans hw⟩

/-- Equivariant maps agreeing on an initial label agree on the universal point. -/
theorem modHom_ext_at_initial_label {Q R : Mod (Over S) G.X}
    (f g : Q ⟶ R) {l : SchemeActionLabels G Q} (hl : IsInitial l)
    (h : (schemeActionLabelsMap G f).obj l = (schemeActionLabelsMap G g).obj l) :
    f.hom = g.hom := by
  let t := unitLabel (G := G) (Q := Q) (𝟙 Q.X)
  let a := (schemeActionLabelsMap G f).map (hl.to t)
  let d := (schemeActionLabelsMap G g).map (hl.to t)
  have hb : a.base = eqToHom (congrArg Grothendieck.base h) ≫ d.base ≫
      eqToHom (show (schemeActionLabelsMap G g |>.obj t).base =
        (schemeActionLabelsMap G f |>.obj t).base from rfl) := by
    change (hl.to t).base = eqToHom (show l.base = l.base from rfl) ≫
      (hl.to t).base ≫ eqToHom (show t.base = t.base from rfl)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain ⟨w, -⟩ := label_transport_conj a d h rfl hb
  change unitLabel (G := G) (Q := R) (𝟙 Q.X ≫ f.hom) =
    unitLabel (G := G) (Q := R) (𝟙 Q.X ≫ g.hom) at w
  rw [Category.id_comp, Category.id_comp] at w
  have he : (⟨⟨f.hom⟩⟩ : ULift.{u} (Discrete (Q.X ⟶ R.X))) = ⟨⟨g.hom⟩⟩ :=
    eq_of_heq (Grothendieck.mk.inj w).2
  exact congrArg (fun s : ULift.{u} (Discrete (Q.X ⟶ R.X)) => s.down.as) he

/-- A torsor arrow with split source is determined by its effect on an initial label. -/
theorem torsor_ext_at_initial_label {x y : StackActionQuotientTotal G A}
    (f g : x ⟶ y) {l : Labels x} (hl : IsInitial l)
    (s : x.base.base ⟶ ((torsorTotalSpace G).obj x.base).X)
    (hs : s ≫ x.base.fiber.π = 𝟙 _)
    (h : (push f).obj l = (push g).obj l) :
    f.base = g.base := by
  have he := modHom_ext_at_initial_label ((torsorTotalSpace G).map f.base)
    ((torsorTotalSpace G).map g.base) hl h
  refine torsorTotal_hom_ext G _ _ ?_ he
  have hb := congrArg (fun t => s ≫ t ≫ y.base.fiber.π) he
  erw [torsorTotalSpace_map_π (G := G) f.base, torsorTotalSpace_map_π (G := G) g.base, ← Category.assoc, hs,
    Category.id_comp, ← Category.assoc, hs, Category.id_comp] at hb
  exact hb

end HodgeAtoms.Stack
