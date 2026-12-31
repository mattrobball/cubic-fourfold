module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem twoFiberProduct_reindex_graph
    {C : Type 1} [Category.{0} C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (q : F ⟶ H) (p : G ⟶ H)
    (r : F ⟶ F) (s : G ⟶ G) (t : H ⟶ H)
    (hq : r ≫ q ≅ q ≫ t) (hp : s ≫ p ≅ p ≫ t)
    (a : LocallyDiscrete Cᵒᵖ)
    (x y : CategoricalPullback (q.app a).toFunctor (p.app a).toFunctor)
    (hf : (r.app a).toFunctor.obj x.fst = y.fst)
    (hs : (s.app a).toFunctor.obj x.snd = y.snd)
    (hx : HEq x.iso.hom (𝟙 ((q.app a).toFunctor.obj x.fst)))
    (hy : HEq y.iso.hom (𝟙 ((q.app a).toFunctor.obj y.fst)))
    (ex : (p.app a).toFunctor.obj x.snd = (q.app a).toFunctor.obj x.fst)
    (eq : (q.app a).toFunctor.obj ((r.app a).toFunctor.obj x.fst) =
      (t.app a).toFunctor.obj ((q.app a).toFunctor.obj x.fst))
    (ep : (p.app a).toFunctor.obj ((s.app a).toFunctor.obj x.snd) =
      (t.app a).toFunctor.obj ((p.app a).toFunctor.obj x.snd))
    (hu : HEq ((hq.hom.as.app a).toNatTrans.app x.fst)
      (𝟙 ((t.app a).toFunctor.obj ((q.app a).toFunctor.obj x.fst))))
    (hv : HEq ((hp.inv.as.app a).toNatTrans.app x.snd)
      (𝟙 ((t.app a).toFunctor.obj ((p.app a).toFunctor.obj x.snd)))) :
    let f := twoFiberProduct.fst.{0,1,0,1} q p
    let g := twoFiberProduct.snd.{0,1,0,1} q p
    let e := (α_ f r q) ≪≫ whiskerLeftIso f hq ≪≫ (α_ f q t).symm ≪≫
      whiskerRightIso (twoFiberProduct.iso.{0,1,0,1} q p) t ≪≫
      (α_ g p t) ≪≫ whiskerLeftIso g hp.symm ≪≫ (α_ g s p).symm
    let B := ((twoFiberProduct.lift.{0,1,0,1} q p (f ≫ r) (g ≫ s) e).app a).toFunctor
    ∃ c : B.obj x ≅ y, HEq c.hom.fst (𝟙 y.fst) := by
  intro f g e B
  have graph {A B C : Type 1} [Category.{1} A] [Category.{1} B] [Category.{1} C]
      {f : A ⥤ C} {g : B ⥤ C} (x y : CategoricalPullback f g)
      (hf : x.fst = y.fst) (hs : x.snd = y.snd)
      (he : HEq x.iso.hom y.iso.hom) :
      ∃ c : x ≅ y, HEq c.hom.fst (𝟙 y.fst) := by
    obtain ⟨a, b, u⟩ := x
    obtain ⟨a', b', v⟩ := y
    change a = a' at hf
    change b = b' at hs
    subst a' b'
    have e : u = v := Iso.ext (eq_of_heq he)
    subst v
    exact ⟨Iso.refl _, HEq.rfl⟩
  refine graph (B.obj x) y hf hs ?_
  have clean {D : Type 1} [Category.{1} D] (K : D ⥤ D)
      {a b z w o : D} (u : a ⟶ K.obj z) (m : z ⟶ w) (v : K.obj w ⟶ b)
      (ha : a = K.obj z) (hb : b = K.obj w) (hw : w = z) (ho : a = o)
      (hu : HEq u (𝟙 (K.obj z))) (hm : HEq m (𝟙 z)) (hv : HEq v (𝟙 (K.obj w))) :
      HEq (𝟙 _ ≫ u ≫ 𝟙 _ ≫ K.map m ≫ 𝟙 _ ≫ v ≫ 𝟙 _) (𝟙 o) := by
    subst o w a b
    rw [eq_of_heq hu, eq_of_heq hm, eq_of_heq hv, K.map_id]
    simp only [Category.id_comp, heq_eq_eq]
  exact (clean (t.app a).toFunctor ((hq.hom.as.app a).toNatTrans.app x.fst)
    x.iso.hom ((hp.inv.as.app a).toNatTrans.app x.snd) eq ep ex
    (congrArg (q.app a).toFunctor.obj hf) hu hx hv).trans hy.symm

end HodgeAtoms.Stack
