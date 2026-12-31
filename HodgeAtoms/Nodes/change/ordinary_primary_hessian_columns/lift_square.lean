module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A natural comparison with a lifted transformation transports its
intertwining isomorphism, even when precomposition is associated differently. -/
theorem liftedComparison_intertwines
    {B B' : Type*} [Bicategory B] [Bicategory B'] (P : B ⥤ᵖ B')
    {F : B ⥤ᵖ Cat.{0, 1}} {G : B' ⥤ᵖ Cat.{0, 1}}
    (i : F ⟶ P.comp G) (j : F.comp catULift.{1} ⟶ P.comp (G.comp catULift.{1}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : B} (f : a ⟶ b),
      (F.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷ (P.comp (G.comp catULift.{1})).map f)
    (r : F ⟶ F) (R : G ⟶ G) (h : i ≫ P.whiskerLeft R ≅ r ≫ i) :
    Nonempty (j ≫ P.whiskerLeft (liftStrongTrans.{1} R) ≅ liftStrongTrans.{1} r ≫ j) := by
  let l := liftStrongTrans.{1} i
  let s := liftStrongTrans.{1} r
  let S := liftStrongTrans.{1} (P.whiskerLeft R)
  let T := P.whiskerLeft (liftStrongTrans.{1} R)
  obtain ⟨u⟩ := liftStrongTrans_vcomp_iso.{1} i (P.whiskerLeft R)
  obtain ⟨v⟩ := liftStrongTrans_vcomp_iso.{1} r i
  let m : l ≫ S ≅ s ≫ l := u.symm ≪≫ liftStrongTransIso h ≪≫ v
  let A (a : B) : (j ≫ T).app a ≅ (l ≫ S).app a := whiskerRightIso (e a) (T.app a)
  let D (a : B) : (s ≫ j).app a ≅ (s ≫ l).app a := whiskerLeftIso (s.app a) (e a)
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => A a ≪≫ Pseudofunctor.StrongTrans.isoApp m a ≪≫ (D a).symm) ?_⟩
  intro a b f
  let X := F.comp catULift.{1}
  let Y := P.comp (G.comp catULift.{1})
  have hex (x : X.obj a) :
      (e b).hom.toNatTrans.app ((X.map f).toFunctor.obj x) ≫
          (l.naturality f).hom.toNatTrans.app x =
        (j.naturality f).hom.toNatTrans.app x ≫
          (Y.map f).toFunctor.map ((e a).hom.toNatTrans.app x) :=
    congrArg (fun z => z.toNatTrans.app x) (he f)
  have square {C : Type 1} [Category.{1} C] {A B D E H K : C}
      (i : A ⟶ B) (j : B ⟶ D) (k : D ⟶ E)
      (u : A ⟶ H) (v : H ⟶ K) (w : K ⟶ E) (z : H ⟶ D)
      (h : i ≫ j = u ≫ z) (g : z ≫ k = v ≫ w) : i ≫ j ≫ k = (u ≫ v) ≫ w := by
    rw [← Category.assoc, h, Category.assoc, g, Category.assoc]
  have ha : X.map f ◁ (A b).hom ≫ ((l ≫ S).naturality f).hom =
      ((j ≫ T).naturality f).hom ≫ (A a).hom ▷ Y.map f := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change (T.app b).toFunctor.map ((e b).hom.toNatTrans.app ((X.map f).toFunctor.obj x)) ≫
        ((l ≫ S).naturality f).hom.toNatTrans.app x =
      ((j ≫ T).naturality f).hom.toNatTrans.app x ≫
        (Y.map f).toFunctor.map ((T.app a).toFunctor.map ((e a).hom.toNatTrans.app x))
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    change (T.app b).toFunctor.map ((e b).hom.toNatTrans.app ((X.map f).toFunctor.obj x)) ≫
        (T.app b).toFunctor.map ((l.naturality f).hom.toNatTrans.app x) ≫
        (T.naturality f).hom.toNatTrans.app ((l.app a).toFunctor.obj x) = _
    have mapSq {C E : Type 1} [Category.{1} C] [Category.{1} E] (K : C ⥤ E)
        {a b c d : C} {i : a ⟶ b} {j : b ⟶ d} {k : a ⟶ c} {l : c ⟶ d}
        (h : i ≫ j = k ≫ l) : K.map i ≫ K.map j = K.map k ≫ K.map l := by
      rw [← K.map_comp, ← K.map_comp, h]
    have hmap := mapSq (T.app b).toFunctor (hex x)
    exact square _ _ _ _ _ _ _ hmap
      ((T.naturality f).hom.toNatTrans.naturality ((e a).hom.toNatTrans.app x))
  have hd : X.map f ◁ (D b).hom ≫ ((s ≫ l).naturality f).hom =
      ((s ≫ j).naturality f).hom ≫ (D a).hom ▷ Y.map f := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change (e b).hom.toNatTrans.app ((s.app b).toFunctor.obj ((X.map f).toFunctor.obj x)) ≫
        ((s ≫ l).naturality f).hom.toNatTrans.app x =
      ((s ≫ j).naturality f).hom.toNatTrans.app x ≫
        (Y.map f).toFunctor.map ((e a).hom.toNatTrans.app ((s.app a).toFunctor.obj x))
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    exact square _ _ _ _ _ _ _
      ((e b).hom.toNatTrans.naturality ((s.naturality f).hom.toNatTrans.app x)).symm
      (hex ((s.app a).toFunctor.obj x))
  have paste {C₁ C₂ C₃ C₄ : Cat.{1,1}} (p : C₁ ⟶ C₂) (q : C₃ ⟶ C₄)
      {i j k n : C₁ ⟶ C₃} {i' j' k' n' : C₂ ⟶ C₄}
      (u : i ≅ j) (v : j ≅ k) (w : n ≅ k) (u' : i' ≅ j') (v' : j' ≅ k') (w' : n' ≅ k')
      (I : p ≫ i' ⟶ i ≫ q) (J : p ≫ j' ⟶ j ≫ q)
      (K : p ≫ k' ⟶ k ≫ q) (N : p ≫ n' ⟶ n ≫ q)
      (hu : p ◁ u'.hom ≫ J = I ≫ u.hom ▷ q) (hv : p ◁ v'.hom ≫ K = J ≫ v.hom ▷ q)
      (hw : p ◁ w'.hom ≫ K = N ≫ w.hom ▷ q) :
      p ◁ (u' ≪≫ v' ≪≫ w'.symm).hom ≫ N = I ≫ (u ≪≫ v ≪≫ w.symm).hom ▷ q := by
    rw [← cancel_mono (w.hom ▷ q)]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp,
      Bicategory.comp_whiskerRight, Category.assoc]
    rw [← Bicategory.comp_whiskerRight w.inv w.hom, w.inv_hom_id, Bicategory.id_whiskerRight,
      Category.comp_id, ← hw, ← Category.assoc (p ◁ w'.inv), ← Bicategory.whiskerLeft_comp,
      w'.inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp, hv,
      ← Category.assoc, hu, Category.assoc]
  have hm := m.hom.as.naturality f
  rw [← Pseudofunctor.StrongTrans.isoApp_hom m b,
    ← Pseudofunctor.StrongTrans.isoApp_hom m a] at hm
  exact paste (X.map f) (Y.map f) (A a) (Pseudofunctor.StrongTrans.isoApp m a) (D a)
    (A b) (Pseudofunctor.StrongTrans.isoApp m b) (D b)
    ((j ≫ T).naturality f).hom ((l ≫ S).naturality f).hom ((s ≫ l).naturality f).hom
    ((s ≫ j).naturality f).hom ha hm hd

end HodgeAtoms.Stack
