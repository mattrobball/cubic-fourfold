module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.Concepts.torus_torsor_affine_test_schemes.space_rep_of_point_data
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.CategoryTheory.HomCongr

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Natural bijections on the points of the full fibre product, retaining
the two endpoint identifications independently of the isomorphism supplied. -/
theorem exists_chart_points_of_pullback_isos {G : SchPseudofunctor.{u}}
    {S U W : Scheme.{u}} (e : (schemeStack S).toSchPseudofunctor ⟶ G)
    (v : (schemeStack U).toSchPseudofunctor ⟶ G)
    (a : G.obj ⟨op S⟩) (b : G.obj ⟨op U⟩)
    (ha : a = (e.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
    (hb : b = (v.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
    (r : W ⟶ S) (π : W ⟶ U)
    (i : ∀ {T : Scheme.{u}} (x : T ⟶ W),
      (G.map (x ≫ r).op.toLoc).toFunctor.obj a ≅ (G.map (x ≫ π).op.toLoc).toFunctor.obj b)
    (hi : ∀ {T : Scheme.{u}} (x y : T ⟶ W), x ≫ r = y ≫ r → x ≫ π = y ≫ π →
      HEq (i x).hom (i y).hom → x = y)
    (hs : ∀ {T : Scheme.{u}} (p : T ⟶ S) (q : T ⟶ U)
      (m : (G.map p.op.toLoc).toFunctor.obj a ⟶ (G.map q.op.toLoc).toFunctor.obj b),
      ∃ (x : T ⟶ W) (_ : x ≫ r = p) (_ : x ≫ π = q), HEq (i x).hom m)
    (hn : ∀ {T T' : Scheme.{u}} (s : T' ⟶ T) (x : T ⟶ W),
      pullHom (F := G) (i x).hom s ((s ≫ x) ≫ r) ((s ≫ x) ≫ π)
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm = (i (s ≫ x)).hom) :
    ∃ (l : ∀ {T : Scheme.{u}} (p : T ⟶ S), (G.map p.op.toLoc).toFunctor.obj a ≅
          (e.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)
      (k : ∀ {T : Scheme.{u}} (q : T ⟶ U), (G.map q.op.toLoc).toFunctor.obj b ≅
          (v.app ⟨op T⟩).toFunctor.obj ⟨⟨q⟩⟩),
      let d (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W) : twoFiberProduct.Fiber.{u+1,u} e v A :=
        ⟨⟨⟨x ≫ r⟩⟩, ⟨⟨x ≫ π⟩⟩, (l (x ≫ r)).symm ≪≫ i x ≪≫ k (x ≫ π)⟩
      (∀ A, Function.Bijective (d A)) ∧
      ∀ {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (x : A.unop ⟶ W),
        d A' (f.unop ≫ x) = (twoFiberProduct.map.{u+1,u} e v f).obj (d A x) := by
  have endpoint {X : Scheme.{u}} (t : (schemeStack X).toSchPseudofunctor ⟶ G)
      (o : G.obj ⟨op X⟩) (ho : o = (t.app ⟨op X⟩).toFunctor.obj ⟨⟨𝟙 X⟩⟩) :
      ∃ j : ∀ {T : Scheme.{u}} (p : T ⟶ X), (G.map p.op.toLoc).toFunctor.obj o ≅
          (t.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩,
        ∀ {T T' : Scheme.{u}} (s : T' ⟶ T) (p : T ⟶ X),
        (G.map s.op.toLoc).toFunctor.map (j p).hom ≫
          (t.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨p⟩⟩ ≫ (j (s ≫ p)).inv =
        (G.mapComp' p.op.toLoc s.op.toLoc (s ≫ p).op.toLoc rfl).inv.toNatTrans.app o := by
    subst o
    refine ⟨fun {T} p => eqToIso (Pseudofunctor.yonedaPullbackApp_toFunctor_obj G X
      ((t.app ⟨op X⟩).toFunctor.obj ⟨⟨𝟙 X⟩⟩) ⟨op T⟩
      (show ULift.{u+1} (Discrete (T ⟶ X)) from ⟨⟨p⟩⟩)).symm ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp G X t ⟨op T⟩)).symm.app ⟨⟨p⟩⟩, ?_⟩
    intro T T' s p
    have h := strongTrans_pull_nat t _ rfl s p
    simp only [eqToIso_refl, Iso.refl_trans] at h
    exact h
  obtain ⟨l, hl⟩ := endpoint e a ha
  obtain ⟨k, hk⟩ := endpoint v b hb
  refine ⟨l, k, ?_⟩
  intro d
  let read (A : Scheme.{u}ᵒᵖ) (y : twoFiberProduct.Fiber.{u+1,u} e v A) :=
    (l y.fst.down.as).hom ≫ y.iso.hom ≫ (k y.snd.down.as).inv
  have hd (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W) : read A (d A x) = (i x).hom :=
    (Iso.homCongr (l (x ≫ r)) (k (x ≫ π))).symm_apply_apply (i x).hom
  have ext (A : Scheme.{u}ᵒᵖ) (y y' : twoFiberProduct.Fiber.{u+1,u} e v A)
      (hp : y.fst.down.as = y'.fst.down.as) (hq : y.snd.down.as = y'.snd.down.as)
      (hm : HEq (read A y) (read A y')) : y = y' := by
    rcases y with ⟨⟨⟨p⟩⟩, ⟨⟨q⟩⟩, m⟩
    rcases y' with ⟨⟨⟨p'⟩⟩, ⟨⟨q'⟩⟩, m'⟩
    change p = p' at hp
    change q = q' at hq
    subst p' q'
    have h : m = m' := Iso.ext ((Iso.homCongr (l p) (k q)).symm.injective (eq_of_heq hm))
    rw [h]
  constructor
  · intro A
    constructor
    · intro x y h
      apply hi x y (congrArg (fun t => t.fst.down.as) h) (congrArg (fun t => t.snd.down.as) h)
      have dep {y₁ y₂ : twoFiberProduct.Fiber.{u+1,u} e v A} (he : y₁ = y₂) :
          HEq (read A y₁) (read A y₂) := by cases he; rfl
      exact (hd A x).symm.heq.trans ((dep h).trans (hd A y).heq)
    · intro y
      obtain ⟨x, hp, hq, h⟩ := hs y.fst.down.as y.snd.down.as (read A y)
      exact ⟨x, ext A _ _ hp hq ((hd A x).heq.trans h)⟩
  · intro A A' f x
    let s := f.unop
    let p := x ≫ r
    let q := x ≫ π
    let F := (G.map s.op.toLoc).toFunctor
    let n := (Cat.Hom.toNatIso (e.naturality s.op.toLoc)).app ⟨⟨p⟩⟩
    let c := (Cat.Hom.toNatIso (G.mapComp' p.op.toLoc s.op.toLoc
      (s ≫ p).op.toLoc rfl)).app a
    have hleft : (l (s ≫ p)).hom ≫ n.hom ≫ F.map (l p).inv = c.hom := by
      have h : F.mapIso (l p) ≪≫ n.symm ≪≫ (l (s ≫ p)).symm = c.symm :=
        Iso.ext (hl s p)
      exact (Category.assoc _ _ _).symm.trans (congrArg Iso.inv h)
    have hr : read A' ((twoFiberProduct.map.{u+1,u} e v f).obj (d A x)) =
        pullHom (F := G) (i x).hom s (s ≫ p) (s ≫ q) rfl rfl := by
      change (l (s ≫ p)).hom ≫
        ((twoFiberProduct.map.{u+1,u} e v f).obj (d A x)).iso.hom ≫ (k (s ≫ q)).inv = _
      rw [show ((twoFiberProduct.map.{u+1,u} e v f).obj (d A x)).iso.hom = n.hom ≫
        F.map ((l p).inv ≫ (i x).hom ≫ (k q).hom) ≫
          (v.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨q⟩⟩ from
            twoFibreProduct_map_obj_iso_hom.{u,u+1} e v f (d A x)]
      change _ = c.hom ≫ F.map (i x).hom ≫
        (G.mapComp' q.op.toLoc s.op.toLoc (s ≫ q).op.toLoc rfl).inv.toNatTrans.app b
      erw [F.map_comp, F.map_comp, ← hleft, ← hk s q]
      have regroup {D : Type (u+1)} [Category.{u} D] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : D}
          (a₁ : X₀ ⟶ X₁) (a₂ : X₁ ⟶ X₂) (a₃ : X₂ ⟶ X₃) (a₄ : X₃ ⟶ X₄)
          (a₅ : X₄ ⟶ X₅) (a₆ : X₅ ⟶ X₆) (a₇ : X₆ ⟶ X₇) :
          a₁ ≫ (a₂ ≫ (a₃ ≫ a₄ ≫ a₅) ≫ a₆) ≫ a₇ =
            (a₁ ≫ a₂ ≫ a₃) ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ := by simp only [Category.assoc]
      exact regroup (l (s ≫ p)).hom n.hom (F.map (l p).inv) (F.map (i x).hom)
        (F.map (k q).hom) ((v.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨q⟩⟩)
        (k (s ≫ q)).inv
    refine ext A' _ _ (Category.assoc _ _ _) (Category.assoc _ _ _) ?_
    refine (hd A' _).heq.trans (((hn s x).symm.heq.trans ?_).trans hr.symm.heq)
    have transport (p' : A'.unop ⟶ S) (q' : A'.unop ⟶ U)
        (hp : s ≫ p = p') (hq : s ≫ q = q') :
        HEq (pullHom (F := G) (i x).hom s p' q' hp hq)
          (pullHom (F := G) (i x).hom s (s ≫ p) (s ≫ q) rfl rfl) := by
      subst p' q'
      rfl
    exact transport _ _ _ _

end HodgeAtoms.Stack
