module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Cancellation of an atlas square from the base-change and outer comparisons

If the right-hand square and the outer rectangle of a square of stacks in groupoids are
2-Cartesian in the fibre direction, and the outer commutation cell is the composite of the left
cell and the right cell componentwise, then the left-hand square is 2-Cartesian.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

section Cancel

open CategoryTheory.Limits

/-- Cancellation for categorical pullback squares of fibres: if the right-hand square and the
outer rectangle are categorical pullbacks, and the outer cell is the composite of the left cell
and the right cell componentwise, then so is the left-hand square. -/
private theorem isEquivalence_left_of_outer_fibre
    {Ab Bb Xb Yb Db Sb : Type 1} [Category.{0} Ab] [Category.{0} Bb]
    [Category.{0} Xb] [Category.{0} Yb] [Category.{0} Db] [Category.{0} Sb]
    (kb : Ab ⥤ Xb) (pb : Ab ⥤ Bb) (fb : Xb ⥤ Yb) (sb : Bb ⥤ Yb)
    (qb : Bb ⥤ Db) (tb : Yb ⥤ Sb) (db : Db ⥤ Sb)
    (cB' : sb ⋙ tb ≅ qb ⋙ db) (cA' : kb ⋙ (fb ⋙ tb) ≅ (pb ⋙ qb) ⋙ db)
    (c' : kb ⋙ fb ≅ pb ⋙ sb)
    (hcomp' : ∀ a : Ab, cA'.hom.app a =
      tb.map (c'.hom.app a) ≫ cB'.hom.app (pb.obj a))
    (hB' : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback tb db Bb).obj
      { fst := sb, snd := qb, iso := cB' }).IsEquivalence)
    (hA' : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback (fb ⋙ tb) db Ab).obj
      { fst := kb, snd := pb ⋙ qb, iso := cA' }).IsEquivalence) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback fb sb Ab).obj
      { fst := kb, snd := pb, iso := c' }).IsEquivalence := by
  let FB := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback tb db Bb).obj
    { fst := sb, snd := qb, iso := cB' }
  let FA := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback (fb ⋙ tb) db Ab).obj
    { fst := kb, snd := pb ⋙ qb, iso := cA' }
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback fb sb Ab).obj
    { fst := kb, snd := pb, iso := c' }
  have : FB.IsEquivalence := hB'
  have : FA.IsEquivalence := hA'
  have hBext : ∀ {x y : Bb} (g h : x ⟶ y),
      sb.map g = sb.map h → qb.map g = qb.map h → g = h :=
    fun g h h₁ h₂ => FB.map_injective (CategoricalPullback.hom_ext h₁ h₂)
  have hfaith : F.Faithful :=
    { map_injective := fun {a a'} g h e => FA.map_injective (CategoricalPullback.hom_ext
        (congrArg (fun w : F.obj a ⟶ F.obj a' => w.fst) e)
        (congrArg (fun w : F.obj a ⟶ F.obj a' => qb.map w.snd) e)) }
  have hfull : F.Full :=
    { map_surjective := fun {a a'} φ => by
        let φf : kb.obj a ⟶ kb.obj a' := φ.fst
        let φs : pb.obj a ⟶ pb.obj a' := φ.snd
        have hφw : fb.map φf ≫ c'.hom.app a' = c'.hom.app a ≫ sb.map φs := φ.w
        have hφnat : tb.map (sb.map φs) ≫ cB'.hom.app (pb.obj a') =
            cB'.hom.app (pb.obj a) ≫ db.map (qb.map φs) := by
          simpa only [Functor.comp_map] using cB'.hom.naturality φs
        have hw : tb.map (fb.map φf) ≫ cA'.hom.app a' =
            cA'.hom.app a ≫ db.map (qb.map φs) := by
          calc
            tb.map (fb.map φf) ≫ cA'.hom.app a'
                = tb.map (fb.map φf) ≫
                    (tb.map (c'.hom.app a') ≫ cB'.hom.app (pb.obj a')) := by
                      rw [hcomp' a']
            _ = (tb.map (fb.map φf) ≫ tb.map (c'.hom.app a')) ≫
                  cB'.hom.app (pb.obj a') := by rw [Category.assoc]
            _ = tb.map (fb.map φf ≫ c'.hom.app a') ≫
                  cB'.hom.app (pb.obj a') := by rw [Functor.map_comp]
            _ = tb.map (c'.hom.app a ≫ sb.map φs) ≫
                  cB'.hom.app (pb.obj a') := by rw [hφw]
            _ = tb.map (c'.hom.app a) ≫ tb.map (sb.map φs) ≫
                  cB'.hom.app (pb.obj a') := by
                    rw [Functor.map_comp, Category.assoc]
            _ = tb.map (c'.hom.app a) ≫
                  (cB'.hom.app (pb.obj a) ≫ db.map (qb.map φs)) := by
                    rw [hφnat]
            _ = (tb.map (c'.hom.app a) ≫ cB'.hom.app (pb.obj a)) ≫
                  db.map (qb.map φs) := by rw [Category.assoc]
            _ = cA'.hom.app a ≫ db.map (qb.map φs) := by rw [hcomp' a]
        obtain ⟨g, hg⟩ := FA.map_surjective
          (show FA.obj a ⟶ FA.obj a' from ⟨φf, qb.map φs, hw⟩)
        have h₁ : kb.map g = φf := congrArg CategoricalPullback.Hom.fst hg
        have h₂ : qb.map (pb.map g) = qb.map φs :=
          congrArg CategoricalPullback.Hom.snd hg
        refine ⟨g, CategoricalPullback.hom_ext h₁ (hBext _ _ ?_ h₂)⟩
        have hn : fb.map (kb.map g) ≫ c'.hom.app a' =
            c'.hom.app a ≫ sb.map (pb.map g) := c'.hom.naturality g
        rw [← cancel_epi (c'.hom.app a)]
        exact hn.symm.trans
          ((congrArg (fun w => fb.map w ≫ c'.hom.app a') h₁).trans hφw) }
  have hess : F.EssSurj :=
    { mem_essImage := fun y => by
        let z : CategoricalPullback (fb ⋙ tb) db :=
          ⟨y.fst, qb.obj y.snd, tb.mapIso y.iso ≪≫ cB'.app y.snd⟩
        let a := FA.objPreimage z
        let e : FA.obj a ≅ z := FA.objObjPreimageIso z
        let e₁ : kb.obj a ≅ y.fst := (CategoricalPullback.π₁ (fb ⋙ tb) db).mapIso e
        let e₂ : qb.obj (pb.obj a) ≅ qb.obj y.snd :=
          (CategoricalPullback.π₂ (fb ⋙ tb) db).mapIso e
        let e₃ : sb.obj (pb.obj a) ≅ sb.obj y.snd :=
          (c'.app a).symm ≪≫ fb.mapIso e₁ ≪≫ y.iso
        have hw₃ : tb.map e₃.hom ≫ cB'.hom.app y.snd =
            cB'.hom.app (pb.obj a) ≫ db.map e₂.hom := by
          have hew : tb.map (fb.map e₁.hom) ≫
              (tb.map y.iso.hom ≫ cB'.hom.app y.snd) =
              cA'.hom.app a ≫ db.map e₂.hom := by
            simpa only [e₁, e₂, e, z, FA, Functor.comp_map, Functor.mapIso_hom,
              Iso.trans_hom, Iso.symm_hom, Iso.app_hom, CategoricalPullback.π₁_map,
              CategoricalPullback.π₂_map,
              CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom]
              using e.hom.w
          have hm : tb.map e₃.hom =
              tb.map (c'.app a).inv ≫ tb.map (fb.map e₁.hom) ≫ tb.map y.iso.hom := by
            simp only [e₃, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
              Functor.map_comp]
          calc
            tb.map e₃.hom ≫ cB'.hom.app y.snd
                = (tb.map (c'.app a).inv ≫ tb.map (fb.map e₁.hom) ≫
                    tb.map y.iso.hom) ≫ cB'.hom.app y.snd := by rw [hm]
            _ = tb.map (c'.app a).inv ≫
                  (tb.map (fb.map e₁.hom) ≫
                    (tb.map y.iso.hom ≫ cB'.hom.app y.snd)) := by
                      rw [Category.assoc, Category.assoc]
            _ = tb.map (c'.app a).inv ≫ (cA'.hom.app a ≫ db.map e₂.hom) := by
                  rw [hew]
            _ = tb.map (c'.app a).inv ≫
                  ((tb.map (c'.hom.app a) ≫ cB'.hom.app (pb.obj a)) ≫
                    db.map e₂.hom) := by rw [hcomp' a]
            _ = (tb.map (c'.app a).inv ≫ tb.map (c'.hom.app a)) ≫
                  cB'.hom.app (pb.obj a) ≫ db.map e₂.hom := by
                    rw [Category.assoc, Category.assoc]
            _ = cB'.hom.app (pb.obj a) ≫ db.map e₂.hom := by
                  have h1 : tb.map (c'.app a).inv ≫ tb.map (c'.hom.app a) = 𝟙 _ := by
                    simpa only [Iso.app_inv, Iso.app_hom] using Iso.inv_hom_id_app_map c' a tb
                  rw [h1, Category.id_comp]
        let ε : FB.obj (pb.obj a) ≅ FB.obj y.snd := CategoricalPullback.mkIso e₃ e₂ hw₃
        let β : pb.obj a ≅ y.snd := FB.preimageIso ε
        have hβ : sb.map β.hom = e₃.hom :=
          congrArg CategoricalPullback.Hom.fst (FB.map_preimage ε.hom)
        refine ⟨a, ⟨CategoricalPullback.mkIso e₁ β ?_⟩⟩
        change fb.map e₁.hom ≫ y.iso.hom = c'.hom.app a ≫ sb.map β.hom
        rw [hβ]
        exact (Iso.hom_inv_id_app_assoc c' a _).symm }
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- Cancellation of a 2-Cartesian square of stacks in groupoids over the stack of a scheme,
using the fibre comparison equivalences for the right-hand square and the outer rectangle and
the explicit component formula for the outer cell as the composite of the left and right
cells. -/
theorem forgettingCancelAtlasSquare
    {A B X Y D S : StackInGroupoids.{0}}
    (k : A.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (s : B.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (q : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (t : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (d : D.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (c : k ≫ f ≅ p ≫ s) (cB : s ≫ t ≅ q ≫ d)
    (cA : k ≫ (f ≫ t) ≅ (p ≫ q) ≫ d)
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
          snd := ((p.app b).toFunctor ⋙ (q.app b).toFunctor)
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cA b) }).IsEquivalence)
    (hcomp : ∀ (b : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (a : A.toSchPseudofunctor.obj b),
      (cA.hom.as.app b).toNatTrans.app a =
        (t.app b).toFunctor.map ((c.hom.as.app b).toNatTrans.app a) ≫
          (cB.hom.as.app b).toNatTrans.app ((p.app b).toFunctor.obj a)) :
    ∃ Q : TwoCartesianSquare f s,
      Q.apex = A.toSchPseudofunctor ∧ HEq Q.fst k ∧ HEq Q.snd p := by
  have hfib : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app b).toFunctor (s.app b).toFunctor (A.toSchPseudofunctor.obj b)).obj
        { fst := (k.app b).toFunctor
          snd := (p.app b).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c b) }).IsEquivalence := by
    intro b
    refine isEquivalence_left_of_outer_fibre
      (k.app b).toFunctor (p.app b).toFunctor (f.app b).toFunctor (s.app b).toFunctor
      (q.app b).toFunctor (t.app b).toFunctor (d.app b).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cB b))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cA b))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c b))
      ?_ (hB b) (hA b)
    intro a
    simpa only [CategoryTheory.Cat.Hom.toNatIso_hom,
      CategoryTheory.Pseudofunctor.StrongTrans.isoApp_hom] using hcomp b a
  let Q : TwoCartesianSquare f s :=
    { isGroupoidValued_source := X.isGroupoid
      isGroupoidValued_target := Y.isGroupoid
      isGroupoidValued_base := B.isGroupoid
      apex := A.toSchPseudofunctor
      fst := k
      snd := p
      comm := c
      isEquivalence := fun b => hfib ⟨b⟩ }
  exact ⟨Q, rfl, HEq.rfl, HEq.rfl⟩

end Cancel

end HodgeAtoms.Stack
