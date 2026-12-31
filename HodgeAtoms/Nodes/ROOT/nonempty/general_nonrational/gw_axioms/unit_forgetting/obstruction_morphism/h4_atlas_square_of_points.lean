module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_atlas_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_cancel_atlas
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A map of two charts agreeing on represented points induces a Cartesian
square. The projection cells of the two charts are retained. -/
theorem forgettingAtlasSquareOfPoints
    {A B X Y S : StackInGroupoids.{0}} {T : Scheme.{0}}
    (k : A.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (s : B.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (q : B.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (t : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (d : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (R : SpaceRep t d) (v : A.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (hv : v = p ≫ q)
    (cB : s ≫ t ≅ q ≫ d)
    (cA : k ≫ (f ≫ t) ≅ v ≫ d)
    (hB : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (t.app b).toFunctor (d.app b).toFunctor (B.toSchPseudofunctor.obj b)).obj
        { fst := (s.app b).toFunctor
          snd := (q.app b).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cB b) }).IsEquivalence)
    (hA : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        ((f.app b).toFunctor ⋙ (t.app b).toFunctor) (d.app b).toFunctor
        (A.toSchPseudofunctor.obj b)).obj
        { fst := (k.app b).toFunctor
          snd := (v.app b).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cA b) }).IsEquivalence)
    (hp : ∀ (b : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : A.toSchPseudofunctor.obj b),
      R.pointOf ⟨(f.app b).toFunctor.obj ((k.app b).toFunctor.obj x),
        (v.app b).toFunctor.obj x,
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cA b)).app x⟩ =
      R.pointOf ⟨(s.app b).toFunctor.obj ((p.app b).toFunctor.obj x),
        (q.app b).toFunctor.obj ((p.app b).toFunctor.obj x),
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cB b)).app ((p.app b).toFunctor.obj x)⟩) :
    ∃ Q : TwoCartesianSquare f s,
      Q.apex = A.toSchPseudofunctor ∧ HEq Q.fst k ∧ HEq Q.snd p := by
  subst v
  let α := (α_ k f t) ≪≫ cA
  let β := (α_ p s t) ≪≫ whiskerLeftIso p cB ≪≫ (α_ p q d).symm
  have he (b) (x : A.toSchPseudofunctor.obj b) :
      (α.hom.as.app b).toNatTrans.app x = (cA.hom.as.app b).toNatTrans.app x := by
    change 𝟙 _ ≫ (cA.hom.as.app b).toNatTrans.app x = _
    erw [Category.id_comp]
  have hf (b) (x : A.toSchPseudofunctor.obj b) :
      (β.hom.as.app b).toNatTrans.app x =
        (cB.hom.as.app b).toNatTrans.app ((p.app b).toFunctor.obj x) := by
    change 𝟙 _ ≫ (cB.hom.as.app b).toNatTrans.app ((p.app b).toFunctor.obj x) ≫ 𝟙 _ = _
    erw [Category.id_comp, Category.comp_id]
  refine (forgettingAtlasTransport t d R (k ≫ f) (p ≫ s) (p ≫ q) α β ?_).elim fun c hc => ?_
  swap
  · refine forgettingCancelAtlasSquare (A := A) (B := B) (X := X) (Y := Y)
      (D := schemeStack T) (S := S) k p f s q t d c cB cA hB hA ?_
    intro b x
    exact (he b x).symm.trans ((hc b x).trans (congrArg (_ ≫ ·) (hf b x)))
  · intro b x
    have ha : liftIso t d (k ≫ f) (p ≫ q) α b x =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cA b)).app x := by
      apply Iso.ext
      rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact he b x
    have hb : liftIso t d (p ≫ s) (p ≫ q) β b x =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cB b)).app ((p.app b).toFunctor.obj x) := by
      apply Iso.ext
      rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact hf b x
    have h := hp b x
    erw [← ha, ← hb] at h
    exact h

end HodgeAtoms.Stack
