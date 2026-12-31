module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_roof_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import Mathlib.CategoryTheory.Whiskering

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

variable {C : Type 1} [Category.{1} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]

theorem truncatedDualSquare
    {u v t w : Arrow (Sheaf J AddCommGrpCat.{1})}
    (a : u ⟶ v) (b : t ⟶ w) (i : u ≅ t) (j : v ≅ w)
    (hs : a ≫ j.hom = i.hom ≫ b)
    {P K : PicardStackDiagram Cᵒᵖ} {x : P.Transition} {y : K.Transition}
    (hx : (⟨P,x⟩ : Σ R : PicardStackDiagram Cᵒᵖ, R.Transition) =
      ⟨PicardStackDiagram.ofArrow J t, quotientPicardRestriction J t⟩)
    (hy : (⟨K,y⟩ : Σ R : PicardStackDiagram Cᵒᵖ, R.Transition) =
      ⟨PicardStackDiagram.ofArrow J w, quotientPicardRestriction J w⟩)
    {p : (PicardStackDiagram.ofArrow J u).Hom (PicardStackDiagram.ofArrow J v)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    {q : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J w)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    {c : P.Hom K x y}
    {l : (PicardStackDiagram.ofArrow J u).Hom P (quotientPicardRestriction J _) x}
    {k : (PicardStackDiagram.ofArrow J v).Hom K (quotientPicardRestriction J _) y}
    (hp : IsAdditiveQuotientPushforward J a p)
    (hq : IsAdditiveQuotientPushforward J b q) (hc : HEq c q)
    (hl : HEq l (additiveQuotientPushforward J i.hom))
    (hk : HEq k (additiveQuotientPushforward J j.hom)) :
    Nonempty (map p.toStrongTrans ⋙ map k.toStrongTrans ≅
      map l.toStrongTrans ⋙ map c.toStrongTrans) := by
  cases hx
  cases hy
  obtain rfl := eq_of_heq hc
  rw [eq_of_heq hl, eq_of_heq hk]
  obtain ⟨m, hm, _⟩ := additiveQuotientPushforward_iso_square J a b i j hs p c hp hq
  let e : (show _ ⟶ _ from p.toStrongTrans ≫
      (additiveQuotientPushforward J j.hom).toStrongTrans) ≅
      (additiveQuotientPushforward J i.hom).toStrongTrans ≫ c.toStrongTrans :=
    Pseudofunctor.StrongTrans.isoMk (fun z => @asIso _ _ _ _ (m.app z) (hm z))
      (fun φ => m.naturality φ)
  have he := coGrothendieckMapIso e
  simp only [Pseudofunctor.CoGrothendieck.map_comp_eq] at he
  exact ⟨he⟩

/-- Transport a localized roof across the comparison isomorphisms of truncations. -/
theorem truncatedDualRoof
    {X D : Type*} [Category* X] [Category* D] {Q : X ⥤ D}
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{1})}
    {G : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {c : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (hag : IsDerivedPicardAssignment J T Q H h (@G) (@c))
    {P K L M N : X} (s : P ⟶ K) (r : P ⟶ L)
    (g : Q.obj K ⟶ Q.obj M) (f : Q.obj M ⟶ Q.obj N) (d : Q.obj L ⟶ Q.obj N)
    (hsf : Q.map s ≫ g ≫ f = Q.map r ≫ d)
    {u v w : Arrow (Sheaf J AddCommGrpCat.{1})}
    (a : u ⟶ v) (b : u ⟶ w) (i : u ≅ T.obj P) (j : v ≅ T.obj K) (k : w ≅ T.obj L)
    (hs : a ≫ j.hom = i.hom ≫ T.map s) (hr : b ≫ k.hom = i.hom ≫ T.map r)
    {p : (PicardStackDiagram.ofArrow J u).Hom (PicardStackDiagram.ofArrow J v)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    {q : (PicardStackDiagram.ofArrow J u).Hom (PicardStackDiagram.ofArrow J w)
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)}
    {l : (PicardStackDiagram.ofArrow J v).Hom (H K) (quotientPicardRestriction J _) (h K)}
    {m : (PicardStackDiagram.ofArrow J w).Hom (H L) (quotientPicardRestriction J _) (h L)}
    (hp : IsAdditiveQuotientPushforward J a p)
    (hq : IsAdditiveQuotientPushforward J b q)
    (hl : HEq l (additiveQuotientPushforward J j.hom))
    (hm : HEq m (additiveQuotientPushforward J k.hom)) :
    Nonempty (map p.toStrongTrans ⋙ map l.toStrongTrans ⋙ map (@G K M g).toStrongTrans ⋙
      map (@G M N f).toStrongTrans ≅
      map q.toStrongTrans ⋙ map m.toStrongTrans ⋙ map (@G L N d).toStrongTrans) := by
  have lift (A : PicardStackDiagram Cᵒᵖ) (x : A.Transition)
      (hx : (⟨A,x⟩ : Σ R : PicardStackDiagram Cᵒᵖ, R.Transition) =
        ⟨PicardStackDiagram.ofArrow J (T.obj P), quotientPicardRestriction J _⟩) :
      ∃ t : (PicardStackDiagram.ofArrow J u).Hom A (quotientPicardRestriction J _) x,
        HEq t (additiveQuotientPushforward J i.hom) := by
    cases hx
    exact ⟨_, HEq.rfl⟩
  obtain ⟨t, ht⟩ := lift _ _ (hag.1 P)
  obtain ⟨_,hs',hs''⟩ := hag.2.1 s
  obtain ⟨_,hr',hr''⟩ := hag.2.1 r
  obtain ⟨e₁⟩ := truncatedDualSquare J a _ i j hs (hag.1 P) (hag.1 K) hp hs' hs'' ht hl
  obtain ⟨e₂⟩ := truncatedDualSquare J b _ i k hr (hag.1 P) (hag.1 L) hq hr' hr'' ht hm
  obtain ⟨z,hz,_⟩ := derivedPicardRoof_assignment hag.2.2 s r g f d hsf
  let e : (show (H P).diagram ⟶ (H N).diagram from (c s).toStrongTrans ≫
      (@G K M g).toStrongTrans ≫ (@G M N f).toStrongTrans) ≅
      (c r).toStrongTrans ≫ (@G L N d).toStrongTrans :=
    Pseudofunctor.StrongTrans.isoMk (fun x => @asIso _ _ _ _ (z.app x) (hz x))
      (fun φ => z.naturality φ)
  have he := coGrothendieckMapIso e
  simp only [Pseudofunctor.CoGrothendieck.map_comp_eq] at he
  exact ⟨Functor.isoWhiskerRight e₁ (map (@G K M g).toStrongTrans ⋙ map (@G M N f).toStrongTrans)
    ≪≫ Functor.isoWhiskerLeft (map t.toStrongTrans) he ≪≫
    Functor.isoWhiskerRight e₂.symm (map (@G L N d).toStrongTrans)⟩

end HodgeAtoms.Stack
