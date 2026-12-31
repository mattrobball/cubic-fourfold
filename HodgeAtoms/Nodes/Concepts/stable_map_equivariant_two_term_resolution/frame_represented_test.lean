module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut
import HodgeAtoms.Nodes.def.stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_action_points
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_points
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian_change

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

open scoped MonObj

variable {B : SchPseudofunctor.{u}} {S : Scheme.{u}} {G U W U' W' : Over S} [GrpObj G]
    (e : (schemeStack S).toSchPseudofunctor ⟶ B)
    (a : ∀ T : Over S, (T ⟶ G) ≃
      ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
       (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩))
    (t : (schemeStack U.left).toSchPseudofunctor ⟶ B) (π : W ⟶ U)

set_option backward.isDefEq.respectTransparency false in
/-- A test scheme representing the comparison with a fixed object, retaining its point description and compatible action by precomposition on isomorphisms. -/
structure FrameRepresentedTest [ModObj G W] where
  d : ∀ A : Scheme.{u}ᵒᵖ, (A.unop ⟶ W.left) → twoFiberProduct.Fiber.{u+1,u} e t A
  bij : ∀ A, Function.Bijective (d A)
  nat : ∀ {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (x : A.unop ⟶ W.left),
      d A' (f.unop ≫ x) = (twoFiberProduct.map.{u+1,u} e t f).obj (d A x)
  snd : ∀ A x, (d A x).snd = ULift.up (Discrete.mk (x ≫ π.left))
  E : ∀ (T : Over S) (p : T ⟶ U), {x : T ⟶ W // x ≫ π = p} ≃
        ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
          (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩)
  point : ∀ (T : Over S) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}), d (op T.left) x.val.left =
        ⟨⟨⟨T.hom⟩⟩,⟨⟨p.left⟩⟩, E T p x⟩
  action : ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}) (g : T ⟶ G),
        g • x.val = ((E T p).symm (a T g ≪≫ E T p x)).val

set_option backward.isDefEq.respectTransparency false in
/-- A scheme representing the comparison fibre with the prescribed projections acquires the precomposition action and its compatible fibre coordinates. -/
theorem frameRepresentedTestExists
    (ha : ∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G),
        a T' (f ≫ g) = framePointRestriction e f.left T.hom T'.hom (Over.w f).symm ≪≫
          (B.map f.left.op.toLoc).toFunctor.mapIso (a T g) ≪≫
          (framePointRestriction e f.left T.hom T'.hom (Over.w f).symm).symm)
    (ho : ∀ T, a T 1 = Iso.refl _) (hm : ∀ T x y, a T (x * y) = a T x ≪≫ a T y)
    (D : SpaceRep e t) (i : yoneda.obj W.left ≅ D.space)
    (hi : i.hom ≫ D.toBase = yoneda.map π.left)
    (hbase : ∀ (A : Scheme.{u}ᵒᵖ) (x : twoFiberProduct.Fiber.{u+1,u} e t A),
      x.fst = ULift.up (Discrete.mk (x.snd.down.as ≫ U.hom))) :
    ∃ (_act : ModObj G W), Nonempty (FrameRepresentedTest e a t π) := by
  obtain ⟨d,hd,hn,hs⟩ := frameSpaceRepPoints D π.left i hi
  have hf (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W.left) :
      (d A x).fst = ULift.up (Discrete.mk (x ≫ W.hom)) := by
    rw [hbase,hs]
    exact congrArg (fun g => ULift.up (Discrete.mk g))
      ((Category.assoc x π.left U.hom).trans (congrArg (x ≫ ·) (Over.w π)))
  obtain ⟨act,E,hE,hact⟩ := frameActionPointEquiv e t π d hd hn hf hs a ha ho hm
  exact ⟨act,⟨⟨d,hd,hn,hs,E,hE,hact⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Natural postcomposition of comparison isomorphisms gives an equivariant cartesian map of represented tests with the prescribed effect on points. -/
theorem frameRepresentedChange
    [ModObj G W] (P : FrameRepresentedTest e a t π)
    (t' : (schemeStack U'.left).toSchPseudofunctor ⟶ B) (π' : W' ⟶ U') [ModObj G W']
    (P' : FrameRepresentedTest e a t' π') (k : U ⟶ U')
    (β : ∀ (T : Over S) (p : T ⟶ U), (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩ ≅
      (t'.app ⟨op T.left⟩).toFunctor.obj ⟨⟨(p ≫ k).left⟩⟩)
    (hβ : ∀ {T T' : Over S} (g : T' ⟶ T) (p : T ⟶ U) (q : T' ⟶ U) (h : g ≫ p = q),
      framePointRestriction t g.left p.left q.left (congrArg CommaMorphism.left h.symm) ≪≫
        (B.map g.left.op.toLoc).toFunctor.mapIso (β T p) = β T' q ≪≫
        framePointRestriction t' g.left (p ≫ k).left (q ≫ k).left
          (congrArg CommaMorphism.left (show q ≫ k = g ≫ p ≫ k by rw [← Category.assoc,h]))) :
    ∃ (f : W ⟶ W') (hf : f ≫ π' = π ≫ k), IsPullback f π π' k ∧ IsModHom G f ∧
      ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}),
        P'.E T (p ≫ k) ⟨x.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,x.property]⟩ =
          P.E T p x ≪≫ β T p := by
  let D : Over S → Type (u+1) := fun T : Over S => B.obj ⟨op T.left⟩
  let X := fun T : Over S => (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩
  let Y := fun (T : Over S) (p : T ⟶ U) => (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩
  let Y' := fun (T : Over S) (p : T ⟶ U') => (t'.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩
  obtain ⟨f,hf,hp,hc⟩ := framePointChangeExists D X π Y P.E π' Y' P'.E k β
    (fun {T T' : Over S} (g : T' ⟶ T) => (B.map g.left.op.toLoc).toFunctor)
    (fun {T T' : Over S} (g : T' ⟶ T) => framePointRestriction e g.left _ _ (Over.w g).symm)
    (fun {T T' : Over S} (g : T' ⟶ T) p q h => framePointRestriction t g.left p.left q.left (congrArg CommaMorphism.left h.symm))
    (fun {T T' : Over S} (g : T' ⟶ T) p q h => framePointRestriction t' g.left p.left q.left (congrArg CommaMorphism.left h.symm))
    (by
      intro T T' f p q h x
      apply frameIsoRestriction e t f.left T.hom T'.hom (Over.w f).symm
        p.left q.left (congrArg CommaMorphism.left h.symm)
      rw [← P.point,← P.point]
      exact P.nat f.left.op x.val.left)
    (by
      intro T T' f p q h x
      apply frameIsoRestriction e t' f.left T.hom T'.hom (Over.w f).symm
        p.left q.left (congrArg CommaMorphism.left h.symm)
      rw [← P'.point,← P'.point]
      exact P'.nat f.left.op x.val.left) (fun g p q h => hβ g p q h)
  exact ⟨f,hf,hp,frameIsoChartChange D X π a Y P.E P.action π' Y' P'.E P'.action
    f k hf (fun T p => ⟨β T p,hc T p⟩),hc⟩

end HodgeAtoms
