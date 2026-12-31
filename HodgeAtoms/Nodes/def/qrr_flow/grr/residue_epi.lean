module

public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Differentials
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_calculus

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.Scheme.Hom (relativeDifferentialsMap)
namespace HodgeAtoms

local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

variable {X Y W Z : Scheme.{0}}

/-- Pull back the relative differential of a map over Z to compatible sections. -/
def relativePointedCotangentMap (p : X ⟶ Z) (q : Y ⟶ Z)
    (x : Z ⟶ X) (y : Z ⟶ Y) (f : X ⟶ Y) (hf : f ≫ q = p) (hx : x ≫ f = y) :
    (pullback y).obj Ω(q) ⟶ (pullback x).obj Ω(p) :=
  (pullbackCongr hx).inv.app _ ≫ (pullbackComp x f).inv.app _ ≫
    (pullback x).map (relativeDifferentialsMap f q p (𝟙 Z) (hf.trans (Category.comp_id p).symm))

/-- Relative differentials at compatible sections respect composition. -/
theorem relativePointedCotangentMap_comp (p : X ⟶ Z) (q : Y ⟶ Z) (r : W ⟶ Z)
    (x : Z ⟶ X) (y : Z ⟶ Y) (z : Z ⟶ W) (f : X ⟶ Y) (l : Y ⟶ W) (m : X ⟶ W)
    (hf : f ≫ q = p) (hl : l ≫ r = q) (hm : m ≫ r = p)
    (hx : x ≫ f = y) (hy : y ≫ l = z) (hz : x ≫ m = z) (he : f ≫ l = m) :
    relativePointedCotangentMap q r y z l hl hy ≫ relativePointedCotangentMap p q x y f hf hx =
      relativePointedCotangentMap p r x z m hm hz := by
  subst m
  have e := Stack.pullbackComp_assoc_of_eq (g := f) (h := l) rfl hx hz hy (Ω(r))
  have er : (pullbackCongr (rfl : f ≫ l = f ≫ l)).hom.app (Ω(r)) = 𝟙 _ := by
    simp [pullbackCongr]
  rw [er, Category.comp_id] at e
  unfold relativePointedCotangentMap
  have hc := Stacks.AlgebraicGeometry.relativeDifferentialsMap_comp_overBase
    (Over.homMk f hf : Over.mk p ⟶ Over.mk q) (Over.homMk l hl : Over.mk q ⟶ Over.mk r)
  dsimp only [Over.homMk_left, Over.mk_hom] at hc
  rw [← hc]
  rw [← cancel_epi ((pullbackCongr hz).hom.app (Ω(r))),
    ← cancel_epi ((pullbackComp x (f ≫ l)).hom.app (Ω(r))),
    ← cancel_epi ((pullback x).map ((pullbackComp f l).hom.app (Ω(r))))]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ ((pullbackComp x (f ≫ l)).hom.app _), e]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (pullbackCongr hx).hom.naturality_assoc, Iso.hom_inv_id_app_assoc,
    ← (pullbackComp x f).hom.naturality_assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc ((pullback x).map ((pullbackComp f l).hom.app _)),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The identity acts trivially on relative cotangents at a section. -/
theorem relativePointedCotangentMap_id (p : X ⟶ Z) (x : Z ⟶ X) :
    relativePointedCotangentMap p p x x (𝟙 X) (Category.id_comp p) (Category.comp_id x) = 𝟙 _ := by
  let d := relativePointedCotangentMap p p x x (𝟙 X) (Category.id_comp p) (Category.comp_id x)
  have : IsIso d := by
    have h := Stacks.AlgebraicGeometry.relativeDifferentialsMap_id_overBase (Over.mk p)
    dsimp only [Over.mk_left, Over.mk_hom] at h
    unfold d relativePointedCotangentMap
    rw [h]
    infer_instance
  change d = _
  rw [← cancel_epi d, Category.comp_id]
  exact relativePointedCotangentMap_comp p p p x x x (𝟙 X) (𝟙 X) (𝟙 X)
    _ _ _ _ _ _ (Category.comp_id _)

/-- A map factoring through the base has zero relative differential. -/
theorem relativePointedCotangentMap_const (p : X ⟶ Z) (q : Y ⟶ Z)
    (x : Z ⟶ X) (y : Z ⟶ Y) (hx : x ≫ p = 𝟙 Z) (hy : y ≫ q = 𝟙 Z)
    (f : X ⟶ Y) (hf : f ≫ q = p) (h : x ≫ f = y) (he : p ≫ y = f) :
    relativePointedCotangentMap p q x y f hf h = 0 := by
  rw [← relativePointedCotangentMap_comp p (𝟙 Z) q x (𝟙 Z) y p y f
    (Category.comp_id _) hy hf hx (Category.id_comp _) h he]
  have hz := Stacks.AlgebraicGeometry.Scheme.Hom.isZero_relativeDifferentials_of_mono (𝟙 Z)
  rw [((pullback (𝟙 Z)).map_isZero hz).eq_zero_of_tgt
    (relativePointedCotangentMap (𝟙 Z) q (𝟙 Z) y y hy (Category.id_comp _)), Limits.zero_comp]

open CategoryTheory.Limits hiding pullback

/-- The two retractions of a pushout of sections split the cotangent comparison. -/
theorem qrrCoverBranchSplit {C L R : Scheme.{0}}
    (g : C ⟶ Z) (l : L ⟶ C) (r : R ⟶ C) (g₁ : L ⟶ Z) (g₂ : R ⟶ Z)
    (s₁ : Z ⟶ L) (s₂ : Z ⟶ R) (hs₁ : s₁ ≫ g₁ = 𝟙 Z) (hs₂ : s₂ ≫ g₂ = 𝟙 Z)
    (po : IsPushout s₁ s₂ l r) (hl : l ≫ g = g₁) (hr : r ≫ g = g₂) :
    ∃ e : (pullback (s₁ ≫ l)).obj Ω(g) ⟶ (pullback s₂).obj Ω(g₂) ⊞ (pullback s₁).obj Ω(g₁),
      Epi e := by
  let t := s₁ ≫ l
  have ht : s₂ ≫ r = t := po.w.symm
  let a := po.desc (𝟙 L) (g₂ ≫ s₁) (by rw [← Category.assoc, hs₂, Category.id_comp, Category.comp_id])
  let b := po.desc (g₁ ≫ s₂) (𝟙 R) (by rw [← Category.assoc, hs₁, Category.id_comp, Category.comp_id])
  have la : l ≫ a = 𝟙 L := po.inl_desc _ _ _
  have ra : r ≫ a = g₂ ≫ s₁ := po.inr_desc _ _ _
  have lb : l ≫ b = g₁ ≫ s₂ := po.inl_desc _ _ _
  have rb : r ≫ b = 𝟙 R := po.inr_desc _ _ _
  have ha : a ≫ g₁ = g := by
    apply po.hom_ext
    · rw [← Category.assoc, la, Category.id_comp, hl]
    · rw [← Category.assoc, ra, Category.assoc, hs₁, Category.comp_id, hr]
  have hb : b ≫ g₂ = g := by
    apply po.hom_ext
    · rw [← Category.assoc, lb, Category.assoc, hs₂, Category.comp_id, hl]
    · rw [← Category.assoc, rb, Category.id_comp, hr]
  have ta : t ≫ a = s₁ := by unfold t; rw [Category.assoc, la, Category.comp_id]
  have tb : t ≫ b = s₂ := by rw [← ht, Category.assoc, rb, Category.comp_id]
  let dl := relativePointedCotangentMap g₁ g s₁ t l hl rfl
  let dr := relativePointedCotangentMap g₂ g s₂ t r hr ht
  let da := relativePointedCotangentMap g g₁ t s₁ a ha ta
  let db := relativePointedCotangentMap g g₂ t s₂ b hb tb
  have hla : da ≫ dl = 𝟙 _ :=
    (relativePointedCotangentMap_comp g₁ g g₁ s₁ t s₁ l a (𝟙 L) hl ha
      (Category.id_comp _) rfl ta (Category.comp_id _) la).trans (relativePointedCotangentMap_id _ _)
  have hrb : db ≫ dr = 𝟙 _ :=
    (relativePointedCotangentMap_comp g₂ g g₂ s₂ t s₂ r b (𝟙 R) hr hb
      (Category.id_comp _) ht tb (Category.comp_id _) rb).trans (relativePointedCotangentMap_id _ _)
  have hra : da ≫ dr = 0 :=
    (relativePointedCotangentMap_comp g₂ g g₁ s₂ t s₁ r a (r ≫ a) hr ha
      (by rw [Category.assoc, ha, hr]) ht ta (by rw [← Category.assoc, ht, ta]) rfl).trans
        (relativePointedCotangentMap_const _ _ _ _ hs₂ hs₁ _ _ _ ra.symm)
  have hlb : db ≫ dl = 0 :=
    (relativePointedCotangentMap_comp g₁ g g₂ s₁ t s₂ l b (l ≫ b) hl hb
      (by rw [Category.assoc, hb, hl]) rfl tb (by rw [← Category.assoc]; exact tb) rfl).trans
        (relativePointedCotangentMap_const _ _ _ _ hs₁ hs₂ _ _ _ lb.symm)
  have hsplit : biprod.desc db da ≫ biprod.lift dr dl = 𝟙 _ := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
        biprod.lift_snd, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd, hla, hrb, hra, hlb]
  exact ⟨_, ⟨fun u v w => by
    rw [← Category.id_comp u, ← Category.id_comp v, ← hsplit, Category.assoc, w, Category.assoc]⟩⟩

/-- The relative cotangent space at a section that becomes a pushout node
after base change surjects onto the two branch cotangent lines. -/
theorem qrrCoverBranchEpi {X V Z C L R : Scheme.{0}} (p : X ⟶ V) (inc : Z ⟶ X)
    (a : C ⟶ X) (g : C ⟶ Z) (l : L ⟶ C) (r : R ⟶ C) (g₁ : L ⟶ Z) (g₂ : R ⟶ Z)
    (s₁ : Z ⟶ L) (s₂ : Z ⟶ R) (hs₁ : s₁ ≫ g₁ = 𝟙 Z) (hs₂ : s₂ ≫ g₂ = 𝟙 Z)
    (pb : IsPullback a g p (inc ≫ p)) (po : IsPushout s₁ s₂ l r)
    (hl : l ≫ g = g₁) (hr : r ≫ g = g₂) (hi : s₁ ≫ l ≫ a = inc) :
    ∃ e : (pullback inc).obj Ω(p) ⟶ (pullback s₂).obj Ω(g₂) ⊞ (pullback s₁).obj Ω(g₁), Epi e := by
  obtain ⟨e, he⟩ := qrrCoverBranchSplit g l r g₁ g₂ s₁ s₂ hs₁ hs₂ po hl hr
  have := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback
    a g p (inc ≫ p) pb
  let iso := (pullbackCongr ((Category.assoc s₁ l a).trans hi)).symm.app Ω(p) ≪≫
    (pullbackComp (s₁ ≫ l) a).symm.app Ω(p) ≪≫
    (pullback (s₁ ≫ l)).mapIso (asIso (relativeDifferentialsMap a p g (inc ≫ p) pb.w))
  exact ⟨iso.hom ≫ e, inferInstance⟩

end HodgeAtoms
