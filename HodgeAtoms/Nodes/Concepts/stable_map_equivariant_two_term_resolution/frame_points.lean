module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A scheme representing a two-fibre product of two scheme charts gives pointwise bijections to the categorical pullbacks that commute strictly with restriction and the prescribed base projection. -/
theorem frameSpaceRepPoints {B : SchPseudofunctor.{u}} {S U W : Scheme.{u}}
    {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {t : (schemeStack U).toSchPseudofunctor ⟶ B}
    (D : SpaceRep e t) (π : W ⟶ U)
    (j : yoneda.obj W ≅ D.space) (h : j.hom ≫ D.toBase = yoneda.map π) :
    ∃ d : ∀ A : Scheme.{u}ᵒᵖ, (A.unop ⟶ W) → twoFiberProduct.Fiber.{u+1,u} e t A,
      (∀ A, Function.Bijective (d A)) ∧
      (∀ {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (x : A.unop ⟶ W),
        d A' (f.unop ≫ x) = (twoFiberProduct.map.{u+1,u} e t f).obj (d A x)) ∧
      (∀ A x, (d A x).snd = ULift.up (Discrete.mk (x ≫ π))) := by
  let d (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W) : twoFiberProduct.Fiber.{u+1,u} e t A :=
    (D.equiv A).obj ⟨⟨j.hom.app A x⟩⟩
  have ds (A : Scheme.{u}ᵒᵖ) : IsDiscrete ((schemeStack S).toSchPseudofunctor.obj ⟨A⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj (P := yoneda.obj S) ⟨A⟩
  have du (A : Scheme.{u}ᵒᵖ) : IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨A⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj (P := yoneda.obj U) ⟨A⟩
  refine ⟨d,?_,?_,?_⟩
  · intro A
    have := D.isEquivalence A
    constructor
    · intro x y hxy
      have hpt := (D.equiv A).preimage (X := ⟨⟨j.hom.app A x⟩⟩)
        (Y := ⟨⟨j.hom.app A y⟩⟩) (eqToHom hxy)
      have hd := Pseudofunctor.isDiscrete_ofPresheaf_obj.{u+1} D.space ⟨A⟩
      exact (ConcreteCategory.bijective_of_isIso (j.hom.app A)).1
        (congrArg (fun z => z.down.as) (IsDiscrete.eq_of_hom hpt))
    · intro y
      let z := (D.equiv A).objPreimage y
      obtain ⟨x,hx⟩ := (ConcreteCategory.bijective_of_isIso (j.hom.app A)).2 z.down.as
      refine ⟨x, ?_⟩
      dsimp only [d]
      rw [hx]
      exact IsDiscrete.eq_of_hom ((D.equiv A).objObjPreimageIso y).hom
  · intro A A' f x
    have hx : j.hom.app A' (f.unop ≫ x) = D.space.map f (j.hom.app A x) :=
      ConcreteCategory.congr_hom (j.hom.naturality f) x
    dsimp only [d]
    rw [hx]
    exact IsDiscrete.eq_of_hom ((D.naturality f).hom.app ⟨⟨j.hom.app A x⟩⟩)
  · intro A x
    apply ULift.ext
    apply Discrete.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h A) x

end HodgeAtoms
