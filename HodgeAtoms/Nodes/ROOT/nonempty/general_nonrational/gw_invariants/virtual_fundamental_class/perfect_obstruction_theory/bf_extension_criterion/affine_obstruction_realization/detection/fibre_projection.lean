module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Send the second coordinate of a pullback along a composite to the intermediate base. -/
def affineObstruction_fibreProjection {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ B) (P : C ⥤ A) :
    CategoricalPullback F (P ⋙ F) ⥤ CategoricalPullback F F where
  obj x := ⟨x.fst, P.obj x.snd, x.iso⟩
  map f := ⟨f.fst, P.map f.snd, f.w⟩
  map_id _ := CategoricalPullback.hom_ext rfl (P.map_id _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (P.map_comp _ _)

/-- For a thin intermediate category, the projected object and the second coordinate
together detect isomorphism classes. -/
theorem affineObstruction_project_reflect {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ B) (P : C ⥤ A) (h : ∀ (a b : A) (f g : a ⟶ b), f = g)
    {x y : CategoricalPullback F (P ⋙ F)}
    (e : (affineObstruction_fibreProjection F P).obj x ≅ (affineObstruction_fibreProjection F P).obj y)
    (b : x.snd ≅ y.snd) : Nonempty (x ≅ y) := by
  refine ⟨CategoricalPullback.mkIso ((CategoricalPullback.π₁ F F).mapIso e) b ?_⟩
  exact e.hom.w.trans (congrArg (fun t => x.iso.hom ≫ F.map t) (h _ _ _ _))

set_option quotPrecheck false in
local notation "Obj" f:max t:max => (Pseudofunctor.StrongTrans.app f t).toFunctor
set_option quotPrecheck false in
local notation "Eval" e:max t:max => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e t)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the universal comparison on a test object identifies its
projected point with the one specified by the defining cone. -/
theorem affineObstruction_project_point {U S T K : SchPseudofunctor.{u}}
    (q : U ⟶ S) (p : T ⟶ U)
    (L : K ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q))
    (a : K ⟶ U) (b : K ⟶ T) (θ : a ≫ q ≅ b ≫ p ≫ q)
    (l : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ a)
    (r : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ b)
    (hc : l.hom ▷ q ≫ θ.hom =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        L ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        r.hom ▷ (p ≫ q))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.obj t) :
    let Q := Obj q t
    let P := Obj p t
    let y : CategoricalPullback Q (P ⋙ Q) := (Obj L t).obj x
    Nonempty ((affineObstruction_fibreProjection Q P).obj y ≅
      (⟨(Obj a t).obj x, P.obj ((Obj b t).obj x), (Eval θ t).app x⟩ : CategoricalPullback Q Q)) := by
  intro Q P y
  refine ⟨CategoricalPullback.mkIso ((Eval l t).app x) (P.mapIso ((Eval r t).app x)) ?_⟩
  have h := congrArg (fun m => (m.as.app t).toNatTrans.app x) hc
  change Q.map ((l.hom.as.app t).toNatTrans.app x) ≫ (θ.hom.as.app t).toNatTrans.app x =
    𝟙 _ ≫ y.iso.hom ≫ 𝟙 _ ≫ Q.map (P.map ((r.hom.as.app t).toNatTrans.app x)) at h
  simp only [Category.id_comp] at h
  change Q.map ((Eval l t).hom.app x) ≫ (Eval θ t).hom.app x =
    y.iso.hom ≫ Q.map (P.map ((Eval r t).hom.app x))
  simp only [Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom]
  exact h

end HodgeAtoms.Stack
