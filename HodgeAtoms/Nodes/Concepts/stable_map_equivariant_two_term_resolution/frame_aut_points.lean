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
/-- A represented self-intersection with both projections the structure map is a group over the base. Its points multiply by diagram-order composition of automorphisms. -/
theorem frameAutPointEquiv {B : SchPseudofunctor.{u}} {S : Scheme.{u}} (G : Over S)
    (e : (schemeStack S).toSchPseudofunctor ⟶ B)
    (d : ∀ A : Scheme.{u}ᵒᵖ, (A.unop ⟶ G.left) → twoFiberProduct.Fiber.{u+1,u} e e A)
    (hd : ∀ A, Function.Bijective (d A))
    (hn : ∀ {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (x : A.unop ⟶ G.left),
      d A' (f.unop ≫ x) = (twoFiberProduct.map.{u+1,u} e e f).obj (d A x))
    (hf : ∀ A x, (d A x).fst = ULift.up (Discrete.mk (x ≫ G.hom)))
    (hs : ∀ A x, (d A x).snd = ULift.up (Discrete.mk (x ≫ G.hom))) :
    let X := fun T : Over S => (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩
    ∃ (_inst : GrpObj G) (a : ∀ T : Over S, (T ⟶ G) ≃ (X T ≅ X T)),
      (∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G),
        a T' (f ≫ g) = framePointRestriction e f.left T.hom T'.hom (Over.w f).symm ≪≫
          (B.map f.left.op.toLoc).toFunctor.mapIso (a T g) ≪≫
          (framePointRestriction e f.left T.hom T'.hom (Over.w f).symm).symm) ∧
      (∀ T, a T 1 = Iso.refl _) ∧ ∀ T x y, a T (x * y) = a T x ≪≫ a T y := by
  classical
  intro X
  let U := Over.mk (𝟙 S)
  let π : G ⟶ U := Over.homMk G.hom (Category.comp_id _)
  let p (T : Over S) : T ⟶ U := Over.homMk T.hom (Category.comp_id _)
  obtain ⟨E,hE,_⟩ := frameChartPointEquiv (U := U) (t := e) (e := e) π d hd hn hf hs
  let b (T : Over S) : (T ⟶ G) ≃ {x : T ⟶ G // x ≫ π = p T} :=
    { toFun := fun x => ⟨x,Over.OverMorphism.ext (Over.w x)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let a (T : Over S) : (T ⟶ G) ≃ (X T ≅ X T) := (b T).trans (E T (p T))
  have ha (T : Over S) (g : T ⟶ G) :
      d (op T.left) g.left = ⟨⟨⟨T.hom⟩⟩,⟨⟨T.hom⟩⟩,a T g⟩ := hE T (p T) (b T g)
  let l {T T' : Over S} (f : T' ⟶ T) :=
    framePointRestriction e f.left T.hom T'.hom (Over.w f).symm
  have h {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G) :
      a T' (f ≫ g) = l f ≪≫ (B.map f.left.op.toLoc).toFunctor.mapIso (a T g) ≪≫ (l f).symm := by
    apply frameIsoRestriction e e f.left T.hom T'.hom (Over.w f).symm
      T.hom T'.hom (Over.w f).symm
    rw [← ha, ← ha]
    exact hn f.left.op g.left
  obtain ⟨inst,ho,hm⟩ := frameGroupOfPointEquiv (fun T : Over S => B.obj ⟨op T.left⟩)
    X (fun {T T' : Over S} (f : T' ⟶ T) => (B.map f.left.op.toLoc).toFunctor) l G a h
  exact ⟨inst,a,h,ho,hm⟩

end HodgeAtoms
