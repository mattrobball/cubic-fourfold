module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- The total space of an arrow of marked curves whose base is a given map is the pullback
of the target total space along that map. -/
theorem descendedTotalMap_cart {n : ℕ} {T T' : Scheme.{u}} {X : Family n T} {Y : Family n T'}
    (c : (CoGrothendieck.mk T' Y : CoGrothendieck (markedCurveStack.{u} n)) ⟶
      CoGrothendieck.mk T X)
    (f : T' ⟶ T) (b : c.base = f) :
    IsPullback (markedCurveTotalMap c) (familyOf Y).space.hom.hom
      (familyOf X).space.hom.hom (yoneda.map f) := by
  have hc := (markedCurveTotalMap_cartesian c).1
  rwa [b] at hc

/-- Precomposing the inverse cartesian isomorphism at a member of the sieve with the
pullback projection along a map into that member equals the inverse cartesian isomorphism
at the composite map precomposed with the total map of the corresponding arrow. -/
theorem descendedTotalMap_lift_inv {T : Scheme.{u}} (S : Sieve T)
    {n₁ : ℕ} {X₁ : Family n₁ T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁)
    (φ₁ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₁ h) :
      CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk h'.obj.left (Y₁ h')))
    (p₁ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₁ f).base = f.hom.left ∧ φ₁ f ≫ c₁ h' = c₁ h)
    (hc1 : ∀ h : S.arrows.category,
      IsPullback (markedCurveTotalMap (c₁ h)) (familyOf (Y₁ h)).space.hom.hom
        (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)))
    {i : S.arrows.category} {V : Scheme.{u}} {g : V ⟶ i.obj.left} {q : V ⟶ T}
    (hg : g ≫ i.obj.hom = q) (hq : S.arrows q) :
    pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
        (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
      (hc1 i).isoPullback.inv =
    (hc1 (Presieve.categoryMk S.arrows q hq)).isoPullback.inv ≫
      markedCurveTotalMap (φ₁ (ObjectProperty.homMk (Over.homMk g hg))) := by
  set a := Presieve.categoryMk S.arrows q hq with ha_def
  let hga : a ⟶ i := ObjectProperty.homMk (Over.homMk g hg)
  have hbase1 : (φ₁ hga).base = g := (p₁ hga).1
  have hcomp1 : φ₁ hga ≫ c₁ i = c₁ a := (p₁ hga).2
  have hw1 : markedCurveTotalMap (φ₁ hga) ≫ (familyOf (Y₁ i)).space.hom.hom =
      (familyOf (Y₁ a)).space.hom.hom ≫ yoneda.map g := by
    have hw := (markedCurveTotalMap_cartesian (φ₁ hga)).1.w
    rw [hbase1] at hw
    exact hw
  have hinv_fst : (hc1 a).isoPullback.inv ≫ markedCurveTotalMap (c₁ a) =
      pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q) :=
    (hc1 a).isoPullback_inv_fst
  have hinv_snd : (hc1 a).isoPullback.inv ≫ (familyOf (Y₁ a)).space.hom.hom =
      pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) :=
    (hc1 a).isoPullback_inv_snd
  have hlift_inv : pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
        (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
      (hc1 i).isoPullback.inv =
    (hc1 a).isoPullback.inv ≫ markedCurveTotalMap (φ₁ hga) := by
    have hpost : (pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
          (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
        (hc1 i).isoPullback.inv) ≫ (hc1 i).isoPullback.hom =
      ((hc1 a).isoPullback.inv ≫ markedCurveTotalMap (φ₁ hga)) ≫
        (hc1 i).isoPullback.hom := by
      have hL : (pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
            (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
            (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
          (hc1 i).isoPullback.inv) ≫ (hc1 i).isoPullback.hom =
        pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
          (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hL]
      apply pullback.hom_ext
      · calc (pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
              (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
              (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
            pullback.fst (familyOf X₁).space.hom.hom (yoneda.map (i.obj.hom)))
            = pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q) :=
              pullback.lift_fst _ _ _
          _ = (hc1 a).isoPullback.inv ≫ markedCurveTotalMap (c₁ a) := hinv_fst.symm
          _ = (hc1 a).isoPullback.inv ≫
              (markedCurveTotalMap (φ₁ hga) ≫ markedCurveTotalMap (c₁ i)) :=
              congrArg ((hc1 a).isoPullback.inv ≫ ·)
                ((congrArg markedCurveTotalMap hcomp1.symm).trans
                  (markedCurveTotalMap_comp _ _))
          _ = (((hc1 a).isoPullback.inv ≫ markedCurveTotalMap (φ₁ hga)) ≫
              (hc1 i).isoPullback.hom) ≫
              pullback.fst (familyOf X₁).space.hom.hom (yoneda.map (i.obj.hom)) := by
              simp only [Category.assoc, (hc1 i).isoPullback_hom_fst]
      · calc (pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
              (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
              (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
            pullback.snd (familyOf X₁).space.hom.hom (yoneda.map (i.obj.hom)))
            = pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g :=
              pullback.lift_snd _ _ _
          _ = (hc1 a).isoPullback.inv ≫
              ((familyOf (Y₁ a)).space.hom.hom ≫ yoneda.map g) := by
              simp only [← Category.assoc, hinv_snd]
          _ = (hc1 a).isoPullback.inv ≫
              (markedCurveTotalMap (φ₁ hga) ≫ (familyOf (Y₁ i)).space.hom.hom) := by
              rw [hw1]
          _ = (((hc1 a).isoPullback.inv ≫ markedCurveTotalMap (φ₁ hga)) ≫
              (hc1 i).isoPullback.hom) ≫
              pullback.snd (familyOf X₁).space.hom.hom (yoneda.map (i.obj.hom)) := by
              simp only [Category.assoc, (hc1 i).isoPullback_hom_snd]
    calc pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
          (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
        (hc1 i).isoPullback.inv
        = ((pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
          (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
          (hc1 i).isoPullback.inv) ≫ (hc1 i).isoPullback.hom) ≫
          (hc1 i).isoPullback.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (((hc1 a).isoPullback.inv ≫ markedCurveTotalMap (φ₁ hga)) ≫
          (hc1 i).isoPullback.hom) ≫ (hc1 i).isoPullback.inv := by rw [hpost]
      _ = (hc1 a).isoPullback.inv ≫ markedCurveTotalMap (φ₁ hga) := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact hlift_inv

/-- The middle step of compatibility: after the inverse cartesian isomorphism at the
composite map, the total map of the first arrow followed by the local map at the member
and the total map of the second arrow equals the local map at the composite followed by
its total map. -/
theorem descendedTotalMap_key_mid {T : Scheme.{u}} (S : Sieve T)
    {n₁ k : ℕ} {X₁ : Family n₁ T} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁)
    (φ₁ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₁ h) :
      CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk h'.obj.left (Y₁ h')))
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀)
    (φ₀ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₀ h) :
      CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk h'.obj.left (Y₀ h')))
    (p₀ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₀ f).base = f.hom.left ∧ φ₀ f ≫ c₀ h' = c₀ h)
    (θ : ∀ h : S.arrows.category, (familyOf (Y₁ h)).space.left.obj ⟶ (familyOf (Y₀ h)).space.left.obj)
    (comm : ∀ {h h' : S.arrows.category} (f : h ⟶ h'),
      θ h ≫ markedCurveTotalMap (φ₀ f) = markedCurveTotalMap (φ₁ f) ≫ θ h')
    (hc1 : ∀ h : S.arrows.category,
      IsPullback (markedCurveTotalMap (c₁ h)) (familyOf (Y₁ h)).space.hom.hom
        (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)))
    {a i : S.arrows.category} (hga : a ⟶ i) :
    ((hc1 a).isoPullback.inv ≫ markedCurveTotalMap (φ₁ hga)) ≫
        (θ i ≫ markedCurveTotalMap (c₀ i)) =
      (hc1 a).isoPullback.inv ≫ θ a ≫ markedCurveTotalMap (c₀ a) := by
  let hTm0i : (familyOf (Y₀ i)).space.left.obj ⟶ (familyOf X₀).space.left.obj :=
    markedCurveTotalMap (c₀ i)
  let hinv_a : pullback (familyOf X₁).space.hom.hom (yoneda.map a.obj.hom) ⟶
      (familyOf (Y₁ a)).space.left.obj := (hc1 a).isoPullback.inv
  have hcomp0 : φ₀ hga ≫ c₀ i = c₀ a := (p₀ hga).2
  have hcomp0' : markedCurveTotalMap (φ₀ hga) ≫ markedCurveTotalMap (c₀ i) =
      markedCurveTotalMap (c₀ a) := by
    rw [← markedCurveTotalMap_comp, hcomp0]
  have hcomm : markedCurveTotalMap (φ₁ hga) ≫ (θ i ≫ hTm0i) =
      θ a ≫ (markedCurveTotalMap (φ₀ hga) ≫ hTm0i) := by
    conv_lhs => rw [← Category.assoc]
    conv_rhs => rw [← Category.assoc]
    rw [← comm hga]
  exact (Category.assoc _ _ _).trans
    (congrArg (hinv_a ≫ ·) (hcomm.trans (congrArg (θ a ≫ ·) hcomp0')))

/-- Compatibility over a map into the base that factors through two members of the sieve:
precomposing a descended total map with the pullback projection to a member agrees with
precomposing with the projection to the base map, for both members. -/
theorem descendedTotalMap_key {T : Scheme.{u}} (S : Sieve T)
    {n₁ k : ℕ} {X₁ : Family n₁ T} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁)
    (φ₁ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₁ h) :
      CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk h'.obj.left (Y₁ h')))
    (p₁ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₁ f).base = f.hom.left ∧ φ₁ f ≫ c₁ h' = c₁ h)
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀)
    (φ₀ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₀ h) :
      CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk h'.obj.left (Y₀ h')))
    (p₀ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₀ f).base = f.hom.left ∧ φ₀ f ≫ c₀ h' = c₀ h)
    (θ : ∀ h : S.arrows.category, (familyOf (Y₁ h)).space.left.obj ⟶ (familyOf (Y₀ h)).space.left.obj)
    (comm : ∀ {h h' : S.arrows.category} (f : h ⟶ h'),
      θ h ≫ markedCurveTotalMap (φ₀ f) = markedCurveTotalMap (φ₁ f) ≫ θ h')
    (hc1 : ∀ h : S.arrows.category,
      IsPullback (markedCurveTotalMap (c₁ h)) (familyOf (Y₁ h)).space.hom.hom
        (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)))
    {i : S.arrows.category} {V : Scheme.{u}} {g : V ⟶ i.obj.left} {q : V ⟶ T}
    (hg : g ≫ i.obj.hom = q) (hq : S.arrows q) :
    pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
        (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
      ((hc1 i).isoPullback.inv ≫ θ i ≫ markedCurveTotalMap (c₀ i)) =
    (hc1 (Presieve.categoryMk S.arrows q hq)).isoPullback.inv ≫
      θ (Presieve.categoryMk S.arrows q hq) ≫
      markedCurveTotalMap (c₀ (Presieve.categoryMk S.arrows q hq))  := by
  let hga : (Presieve.categoryMk S.arrows q hq) ⟶ i :=
    ObjectProperty.homMk (Over.homMk g hg)
  have hlift := descendedTotalMap_lift_inv S Y₁ c₁ φ₁ p₁ hc1 hg hq
  have hmid := descendedTotalMap_key_mid S Y₁ c₁ φ₁ Y₀ c₀ φ₀ p₀ θ comm hc1 hga
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (θ i ≫ markedCurveTotalMap (c₀ i))) hlift)).trans hmid

/-- A local map of total spaces followed by the total map of the second arrow lies over
the structure map of the first total space. -/
theorem descendedTotalMap_comp_space_hom_left {T : Scheme.{u}} (S : Sieve T)
    {n₁ k : ℕ} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀)
    (θ : ∀ h : S.arrows.category, (familyOf (Y₁ h)).space.left.obj ⟶ (familyOf (Y₀ h)).space.left.obj)
    (hθ : ∀ h : S.arrows.category, θ h ≫ (familyOf (Y₀ h)).space.hom.hom = (familyOf (Y₁ h)).space.hom.hom)
    (hc0 : ∀ h : S.arrows.category,
      IsPullback (markedCurveTotalMap (c₀ h)) (familyOf (Y₀ h)).space.hom.hom
        (familyOf X₀).space.hom.hom (yoneda.map (h.obj.hom))) :
    ∀ h : S.arrows.category,
      θ h ≫ markedCurveTotalMap (c₀ h) ≫ (familyOf X₀).space.hom.hom =
        (familyOf (Y₁ h)).space.hom.hom ≫ yoneda.map (h.obj.hom) := by
  intro h
  rw [(hc0 h).w, ← Category.assoc (θ h) (familyOf (Y₀ h)).space.hom.hom
    (yoneda.map (h.obj.hom)), hθ h]

/-- The composite of the inverse cartesian isomorphism at a member of the sieve, the given
map of total spaces there, and the total map of the second arrow, lies over the second
projection of the pullback. -/
theorem descendedTotalMap_comp_space_hom {T : Scheme.{u}} (S : Sieve T)
    {n₁ k : ℕ} {X₁ : Family n₁ T} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁)
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀)
    (θ : ∀ h : S.arrows.category, (familyOf (Y₁ h)).space.left.obj ⟶ (familyOf (Y₀ h)).space.left.obj)
    (hc1 : ∀ h : S.arrows.category,
      IsPullback (markedCurveTotalMap (c₁ h)) (familyOf (Y₁ h)).space.hom.hom
        (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)))
    (hE1 : ∀ h : S.arrows.category,
      θ h ≫ markedCurveTotalMap (c₀ h) ≫ (familyOf X₀).space.hom.hom =
        (familyOf (Y₁ h)).space.hom.hom ≫ yoneda.map (h.obj.hom)) :
    ∀ h : S.arrows.category,
      ((hc1 h).isoPullback.inv ≫ θ h ≫ markedCurveTotalMap (c₀ h)) ≫
          (familyOf X₀).space.hom.hom =
        pullback.snd (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)) ≫
          yoneda.map (h.obj.hom) := by
  intro h
  calc ((hc1 h).isoPullback.inv ≫ θ h ≫ markedCurveTotalMap (c₀ h)) ≫
        (familyOf X₀).space.hom.hom
      = (hc1 h).isoPullback.inv ≫
          (θ h ≫ markedCurveTotalMap (c₀ h) ≫ (familyOf X₀).space.hom.hom) := by
        rw [Category.assoc, Category.assoc]
    _ = (hc1 h).isoPullback.inv ≫
          ((familyOf (Y₁ h)).space.hom.hom ≫ yoneda.map (h.obj.hom)) := by
        rw [hE1 h]
    _ = pullback.snd (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)) ≫
          yoneda.map (h.obj.hom) := by
        rw [← Category.assoc, (hc1 h).isoPullback_inv_snd]

/-- The glued map of total spaces over the base, viewed as a map over the base, restricts
along each cartesian arrow to the given local map. -/
theorem descendedTotalMap_assemble {T : Scheme.{u}} (S : Sieve T)
    {n₁ k : ℕ} {X₁ : Family n₁ T} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁)
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀)
    (θ : ∀ h : S.arrows.category, (familyOf (Y₁ h)).space.left.obj ⟶ (familyOf (Y₀ h)).space.left.obj)
    (hc1 : ∀ h : S.arrows.category,
      IsPullback (markedCurveTotalMap (c₁ h)) (familyOf (Y₁ h)).space.hom.hom
        (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)))
    (θ₀ : (familyOf X₁).space.left.obj ⟶ (familyOf X₀).space.left.obj)
    (hθ₀π : θ₀ ≫ (familyOf X₀).space.hom.hom = (familyOf X₁).space.hom.hom)
    (hθ₀eq : ∀ h : S.arrows.category,
      pullback.fst (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)) ≫ θ₀ =
        (hc1 h).isoPullback.inv ≫ θ h ≫ markedCurveTotalMap (c₀ h)) :
    ∃ t : (familyOf X₁).space ⟶ (familyOf X₀).space,
      ∀ h : S.arrows.category, markedCurveTotalMap (c₁ h) ≫ t.left.hom = θ h ≫ markedCurveTotalMap (c₀ h) := by
  refine ⟨Over.homMk (ObjectProperty.homMk θ₀) ?_, ?_⟩
  · ext1
    exact hθ₀π
  · intro h
    show markedCurveTotalMap (c₁ h) ≫ θ₀ = θ h ≫ markedCurveTotalMap (c₀ h)
    calc markedCurveTotalMap (c₁ h) ≫ θ₀
        = (hc1 h).isoPullback.hom ≫
            pullback.fst (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)) ≫ θ₀ :=
          (congrArg (· ≫ θ₀) (hc1 h).isoPullback_hom_fst.symm).trans
            (Category.assoc _ _ _)
      _ = (hc1 h).isoPullback.hom ≫
            ((hc1 h).isoPullback.inv ≫ θ h ≫ markedCurveTotalMap (c₀ h)) := by
          simp only [Category.assoc, hθ₀eq h]
      _ = θ h ≫ markedCurveTotalMap (c₀ h) := by
          simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end HodgeAtoms
