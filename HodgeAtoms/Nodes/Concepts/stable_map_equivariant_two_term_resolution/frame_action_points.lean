module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut
import HodgeAtoms.Nodes.def.stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

open scoped MonObj

set_option backward.isDefEq.respectTransparency false in
/-- The action of the represented automorphism group on a represented chart pullback is precomposition in every comparison fibre. -/
theorem frameActionPointEquiv {B : SchPseudofunctor.{u}} {S : Scheme.{u}} {G U W : Over S} [GrpObj G]
    (e : (schemeStack S).toSchPseudofunctor ⟶ B)
    (t : (schemeStack U.left).toSchPseudofunctor ⟶ B) (π : W ⟶ U)
    (d : ∀ A : Scheme.{u}ᵒᵖ, (A.unop ⟶ W.left) → twoFiberProduct.Fiber.{u+1,u} e t A)
    (hd : ∀ A, Function.Bijective (d A))
    (hn : ∀ {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (x : A.unop ⟶ W.left),
      d A' (f.unop ≫ x) = (twoFiberProduct.map.{u+1,u} e t f).obj (d A x))
    (hf : ∀ A x, (d A x).fst = ULift.up (Discrete.mk (x ≫ W.hom)))
    (hs : ∀ A x, (d A x).snd = ULift.up (Discrete.mk (x ≫ π.left))) :
    let X := fun T : Over S => (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩
    ∀ (a : ∀ T : Over S, (T ⟶ G) ≃ (X T ≅ X T)),
      (∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G),
        a T' (f ≫ g) = framePointRestriction e f.left T.hom T'.hom (Over.w f).symm ≪≫
          (B.map f.left.op.toLoc).toFunctor.mapIso (a T g) ≪≫
          (framePointRestriction e f.left T.hom T'.hom (Over.w f).symm).symm) →
      (∀ T, a T 1 = Iso.refl _) → (∀ T x y, a T (x * y) = a T x ≪≫ a T y) →
    ∃ (_inst : ModObj G W) (E : ∀ (T : Over S) (p : T ⟶ U), {x : T ⟶ W // x ≫ π = p} ≃
        ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
          (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩)),
      (∀ (T : Over S) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}), d (op T.left) x.val.left =
        ⟨⟨⟨T.hom⟩⟩,⟨⟨p.left⟩⟩, E T p x⟩) ∧
      ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}) (g : T ⟶ G),
        g • x.val = ((E T p).symm (a T g ≪≫ E T p x)).val := by
  intro X a h ho hm
  obtain ⟨E,hE,_⟩ := frameChartPointEquiv π d hd hn hf hs
  let l {T T' : Over S} (f : T' ⟶ T) :=
    framePointRestriction e f.left T.hom T'.hom (Over.w f).symm
  let Y (T : Over S) (p : T ⟶ U) := (t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨p.left⟩⟩
  let r {T T' : Over S} (f : T' ⟶ T) (p : T ⟶ U) :=
    framePointRestriction t f.left p.left (f ≫ p).left rfl
  have hr {T T' : Over S} (f : T' ⟶ T) (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}) :
      E T' (f ≫ p) ⟨f ≫ x.val, by rw [Category.assoc, x.property]⟩ =
        l f ≪≫ (B.map f.left.op.toLoc).toFunctor.mapIso (E T p x) ≪≫ (r f p).symm := by
    apply frameIsoRestriction e t f.left T.hom T'.hom (Over.w f).symm
      p.left (f ≫ p).left rfl
    rw [← hE, ← hE]
    exact hn f.left.op x.val.left
  obtain ⟨inst,hsact⟩ := frameActionOfPointEquiv (fun T : Over S => B.obj ⟨op T.left⟩)
    X (fun {T T' : Over S} (f : T' ⟶ T) => (B.map f.left.op.toLoc).toFunctor)
    l π a h ho hm Y r E hr
  exact ⟨inst,E,hE,hsact⟩

end HodgeAtoms
