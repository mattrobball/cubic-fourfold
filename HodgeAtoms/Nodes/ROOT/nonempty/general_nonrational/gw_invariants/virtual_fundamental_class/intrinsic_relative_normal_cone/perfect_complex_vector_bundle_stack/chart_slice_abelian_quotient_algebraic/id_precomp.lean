module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v u v' u'

/-- In `Cat`, the composite right unitor then inverse left unitor has identity components. -/
private theorem csa_unitor_aux {C D : Cat.{v', u'}} (F : C ⟶ D) (X : C) :
    ((Bicategory.rightUnitor F) ≪≫ (Bicategory.leftUnitor F).symm).hom.toNatTrans.app X =
      𝟙 (F.toFunctor.obj X) := by
  rw [Iso.trans_hom]
  change ((Bicategory.rightUnitor F).hom ≫ (Bicategory.leftUnitor F).inv).toNatTrans.app X = _
  rw [Cat.Hom₂.comp_app]
  rw [Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app]
  rw [eqToHom_trans]
  rfl

/-- In `Cat`, the composite left unitor then inverse right unitor has identity components. -/
private theorem csa_unitor_aux_lr {C D : Cat.{v', u'}} (F : C ⟶ D) (X : C) :
    ((Bicategory.leftUnitor F).hom ≫ (Bicategory.rightUnitor F).inv).toNatTrans.app X =
      𝟙 (F.toFunctor.obj X) := by
  rw [Cat.Hom₂.comp_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app]
  rw [eqToHom_trans]
  rfl

private theorem csa_nat_comp_Q {C : Type u} [Category.{v} C]
    (Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
    {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (x : Q.obj a) :
    (Bicategory.rightUnitor (Q.map (f ≫ g)) ≪≫ (Bicategory.leftUnitor (Q.map (f ≫ g))).symm).hom.toNatTrans.app x ≫
      (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.mapComp f g).hom).toNatTrans.app x =
    (Bicategory.whiskerRight (Q.mapComp f g).hom (𝟙 (Q.obj c))).toNatTrans.app x ≫
      (Bicategory.associator (Q.map f) (Q.map g) (𝟙 (Q.obj c))).hom.toNatTrans.app x ≫
      (Bicategory.whiskerLeft (Q.map f)
        (Bicategory.rightUnitor (Q.map g) ≪≫ (Bicategory.leftUnitor (Q.map g)).symm).hom).toNatTrans.app x ≫
      (Bicategory.associator (Q.map f) (𝟙 (Q.obj b)) (Q.map g)).inv.toNatTrans.app x ≫
      (Bicategory.whiskerRight (Bicategory.rightUnitor (Q.map f) ≪≫
        (Bicategory.leftUnitor (Q.map f)).symm).hom (Q.map g)).toNatTrans.app x ≫
      (Bicategory.associator (𝟙 (Q.obj a)) (Q.map f) (Q.map g)).hom.toNatTrans.app x := by
  rw [show (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.mapComp f g).hom).toNatTrans.app x =
      (Q.mapComp f g).hom.toNatTrans.app x from rfl]
  rw [show (Bicategory.whiskerRight (Q.mapComp f g).hom (𝟙 (Q.obj c))).toNatTrans.app x =
      (Q.mapComp f g).hom.toNatTrans.app x from rfl]
  rw [csa_unitor_aux (Q.map (f ≫ g)) x]
  rw [show (Bicategory.whiskerLeft (Q.map f)
      (Bicategory.rightUnitor (Q.map g) ≪≫ (Bicategory.leftUnitor (Q.map g)).symm).hom).toNatTrans.app x =
      ((Bicategory.rightUnitor (Q.map g) ≪≫ (Bicategory.leftUnitor (Q.map g)).symm).hom).toNatTrans.app
        ((Q.map f).toFunctor.obj x) from Cat.whiskerLeft_app _ _ _]
  rw [show (Bicategory.whiskerRight (Bicategory.rightUnitor (Q.map f) ≪≫
      (Bicategory.leftUnitor (Q.map f)).symm).hom (Q.map g)).toNatTrans.app x =
      (Q.map g).toFunctor.map (((Bicategory.rightUnitor (Q.map f) ≪≫
        (Bicategory.leftUnitor (Q.map f)).symm).hom).toNatTrans.app x) from Cat.whiskerRight_app _ _ _]
  have hug := csa_unitor_aux (Q.map g) ((Q.map f).toFunctor.obj x)
  have huf := csa_unitor_aux (Q.map f) x
  rw [hug, huf]
  rw [show (Q.map g).toFunctor.map (𝟙 ((Q.map f).toFunctor.obj x)) =
      𝟙 ((Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) from Functor.map_id _ _]
  rw [show (Bicategory.associator (Q.map f) (Q.map g) (𝟙 (Q.obj c))).hom.toNatTrans.app x =
      eqToHom (by simp) from Cat.associator_hom_app _ _ _ _]
  rw [show (Bicategory.associator (Q.map f) (𝟙 (Q.obj b)) (Q.map g)).inv.toNatTrans.app x =
      eqToHom (by simp) from Cat.associator_inv_app _ _ _ _]
  rw [show (Bicategory.associator (𝟙 (Q.obj a)) (Q.map f) (Q.map g)).hom.toNatTrans.app x =
      eqToHom (by simp) from Cat.associator_hom_app _ _ _ _]
  simp only [Category.id_comp, Category.comp_id, eqToHom_refl]
  refine (Category.id_comp ((Q.mapComp f g).hom.toNatTrans.app x)).trans ?_
  have h : (𝟙 ((Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) :
      (Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x) ⟶ (Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) ≫
      (𝟙 ((Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) :
      (Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x) ⟶ (Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) = 𝟙 _ :=
    Category.comp_id _
  calc (Q.mapComp f g).hom.toNatTrans.app x
      = _ := rfl
    _ = (Q.mapComp f g).hom.toNatTrans.app x ≫ 𝟙 ((Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) := (Category.comp_id _).symm
    _ = (Q.mapComp f g).hom.toNatTrans.app x ≫
          𝟙 ((Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) ≫
          𝟙 ((Q.map g).toFunctor.obj ((Q.map f).toFunctor.obj x)) := by
          rw [Category.comp_id]

/-- Precomposing a pseudofunctor with the identity functor of its source gives a pseudofunctor
equivalent to it. -/
@[blueprint "csa_id_precomp"]
theorem exists_strongTrans_id_precomp {C : Type u} [Category.{v} C]
    (Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) :
    ∃ η : (𝟭 C).op.toPseudofunctor.comp Q ⟶ Q,
      ∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence := by
  refine ⟨{ app := fun a => 𝟙 (Q.obj a)
            naturality := fun f =>
              (Bicategory.rightUnitor (Q.map f)) ≪≫ (Bicategory.leftUnitor (Q.map f)).symm
            naturality_naturality := ?_
            naturality_id := ?_
            naturality_comp := ?_ }, fun U => ?_⟩
  · intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    let S : (Q.map f).toFunctor.obj x ⟶ (Q.map f).toFunctor.obj x :=
      (Q.map₂ (𝟙 f)).toNatTrans.app x
    have hwr : (Bicategory.whiskerRight (((𝟭 C).op.toPseudofunctor.comp Q).map₂ (𝟙 f))
        (𝟙 (Q.obj b))).toNatTrans.app x = S := rfl
    have hwl : (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.map₂ (𝟙 f))).toNatTrans.app x = S := rfl
    have hu : ((Bicategory.rightUnitor (Q.map f) ≪≫ (Bicategory.leftUnitor (Q.map f)).symm).hom).toNatTrans.app x =
        𝟙 ((Q.map f).toFunctor.obj x) := csa_unitor_aux (Q.map f) x
    have hL : (Bicategory.whiskerRight (((𝟭 C).op.toPseudofunctor.comp Q).map₂ (𝟙 f))
        (𝟙 (Q.obj b)) ≫ (Bicategory.rightUnitor (Q.map f) ≪≫
          (Bicategory.leftUnitor (Q.map f)).symm).hom).toNatTrans.app x = S :=
      (rfl : _ = (Bicategory.whiskerRight (((𝟭 C).op.toPseudofunctor.comp Q).map₂ (𝟙 f))
          (𝟙 (Q.obj b))).toNatTrans.app x ≫ ((Bicategory.rightUnitor (Q.map f) ≪≫
            (Bicategory.leftUnitor (Q.map f)).symm).hom).toNatTrans.app x).trans
        ((congrArg (· ≫ _) hwr).trans ((congrArg (S ≫ ·) hu).trans (Category.comp_id S)))
    have hR : ((Bicategory.rightUnitor (Q.map f) ≪≫ (Bicategory.leftUnitor (Q.map f)).symm).hom ≫
        Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.map₂ (𝟙 f))).toNatTrans.app x = S :=
      (rfl : _ = ((Bicategory.rightUnitor (Q.map f) ≪≫
            (Bicategory.leftUnitor (Q.map f)).symm).hom).toNatTrans.app x ≫
          (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.map₂ (𝟙 f))).toNatTrans.app x).trans
        ((congrArg (· ≫ _) hu).trans ((congrArg (𝟙 _ ≫ ·) hwl).trans (Category.id_comp S)))
    exact hL.trans hR.symm
  · intro a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    have hwl : (Bicategory.whiskerLeft (𝟙 (Q.obj a))
        (((𝟭 C).op.toPseudofunctor.comp Q).mapId a).hom).toNatTrans.app x =
        (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.mapId a).hom).toNatTrans.app x := by
      have h := Pseudofunctor.toPseudofunctor_id_comp_mapId Q a
      exact (congrArg (fun k => (Bicategory.whiskerLeft (𝟙 (Q.obj a)) k.hom).toNatTrans.app x) h)
    have hwr : (Bicategory.whiskerRight (((𝟭 C).op.toPseudofunctor.comp Q).mapId a).hom
        (𝟙 (Q.obj a))).toNatTrans.app x =
        (Bicategory.whiskerRight (Q.mapId a).hom (𝟙 (Q.obj a))).toNatTrans.app x := by
      have h := Pseudofunctor.toPseudofunctor_id_comp_mapId Q a
      exact (congrArg (fun k => (Bicategory.whiskerRight k.hom (𝟙 (Q.obj a))).toNatTrans.app x) h)
    -- rewrite target using hwl (a congruence, in the right form)
    -- The LHS already has Q.mapId after rw [hwl] (from before), the RHS still has F.mapId.
    have hR : (Bicategory.whiskerRight (((𝟭 C).op.toPseudofunctor.comp Q).mapId a).hom
        (𝟙 (Q.obj a)) ≫ (Bicategory.leftUnitor (𝟙 (Q.obj a))).hom ≫
        (Bicategory.rightUnitor (𝟙 (Q.obj a))).inv).toNatTrans.app x =
        (Q.mapId a).hom.toNatTrans.app x := by
      refine (rfl : _ = (Bicategory.whiskerRight (((𝟭 C).op.toPseudofunctor.comp Q).mapId a).hom
          (𝟙 (Q.obj a))).toNatTrans.app x ≫
          ((Bicategory.leftUnitor (𝟙 (Q.obj a))).hom ≫
            (Bicategory.rightUnitor (𝟙 (Q.obj a))).inv).toNatTrans.app x).trans ?_
      refine (congrArg (· ≫ _) hwr).trans ?_
      refine (congrArg (· ≫ _)
        (rfl : (Bicategory.whiskerRight (Q.mapId a).hom (𝟙 (Q.obj a))).toNatTrans.app x =
          (Q.mapId a).hom.toNatTrans.app x)).trans ?_
      refine (congrArg (_ ≫ ·) (csa_unitor_aux_lr (𝟙 (Q.obj a) : Q.obj a ⟶ Q.obj a) x)).trans ?_
      exact Category.comp_id _
    refine hR ▸ ?_
    exact (rfl : _ = ((Bicategory.rightUnitor (Q.map (𝟙 a)) ≪≫
        (Bicategory.leftUnitor (Q.map (𝟙 a))).symm).hom).toNatTrans.app x ≫
        (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.mapId a).hom).toNatTrans.app x).trans
      ((congrArg (· ≫ _) (csa_unitor_aux (Q.map (𝟙 a)) x)).trans
        ((congrArg (𝟙 _ ≫ ·)
          (rfl : (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.mapId a).hom).toNatTrans.app x =
            (Q.mapId a).hom.toNatTrans.app x)).trans (Category.id_comp _)))
  · intro a b c f g
    have hmapComp : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c),
        ((𝟭 C).op.toPseudofunctor.comp Q).mapComp f g = Q.mapComp f g := fun f g =>
      Pseudofunctor.toPseudofunctor_id_comp_mapComp Q f g
    -- Reduce to the Q-only comp statement by proving it separately after normalising.
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simp only [Cat.Hom₂.comp_app]
    have hR' : (Bicategory.whiskerRight (((𝟭 C).op.toPseudofunctor.comp Q).mapComp f g).hom
        (𝟙 (Q.obj c))).toNatTrans.app x =
        (Bicategory.whiskerRight (Q.mapComp f g).hom (𝟙 (Q.obj c))).toNatTrans.app x :=
      congrArg (fun k => (Bicategory.whiskerRight k.hom (𝟙 (Q.obj c))).toNatTrans.app x) (hmapComp f g)
    have hL' : (Bicategory.whiskerLeft (𝟙 (Q.obj a))
        (((𝟭 C).op.toPseudofunctor.comp Q).mapComp f g).hom).toNatTrans.app x =
        (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.mapComp f g).hom).toNatTrans.app x :=
      congrArg (fun k => (Bicategory.whiskerLeft (𝟙 (Q.obj a)) k.hom).toNatTrans.app x) (hmapComp f g)
    rw [hR']
    exact csa_nat_comp_Q Q f g x
  · exact inferInstanceAs (𝟭 (Q.obj ⟨op U⟩)).IsEquivalence

end HodgeAtoms.Stack
