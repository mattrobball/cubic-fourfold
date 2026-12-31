module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.MorphismProperty.Basic

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {I' : Type u₁} [Category.{v₁} I'] {I : Type u₂} [Category.{v₂} I]
  {E : Type u₃} [Category.{v₃} E] {B : Type u₄} [Category.{v₄} B]

private noncomputable def extApp (j : I' ⥤ I) {L M : I ⥤ E} (φ : j ⋙ L ⟶ j ⋙ M)
    (hj : Function.Bijective j.obj) (x : I) : L.obj x ⟶ M.obj x :=
  L.map (eqToHom (hj.2 x).choose_spec.symm) ≫ φ.app (hj.2 x).choose ≫
    M.map (eqToHom (hj.2 x).choose_spec)

private theorem extApp_eq (j : I' ⥤ I) {L M : I ⥤ E} (φ : j ⋙ L ⟶ j ⋙ M)
    (hj : Function.Bijective j.obj) {a : I'} {x : I} (h : j.obj a = x) :
    extApp j φ hj x = L.map (eqToHom h.symm) ≫ φ.app a ≫ M.map (eqToHom h) := by
  obtain rfl : (hj.2 x).choose = a := hj.1 ((hj.2 x).choose_spec.trans h.symm)
  rfl

private theorem extApp_obj (j : I' ⥤ I) {L M : I ⥤ E} (φ : j ⋙ L ⟶ j ⋙ M)
    (hj : Function.Bijective j.obj) (a : I') : extApp j φ hj (j.obj a) = φ.app a := by
  rw [extApp_eq j φ hj rfl]
  simp only [eqToHom_refl, Functor.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem extApp_naturality_of_inImage (j : I' ⥤ I) {L M : I ⥤ E}
    (φ : j ⋙ L ⟶ j ⋙ M) (hj : Function.Bijective j.obj) {x y : I} {p : x ⟶ y}
    (hp : (⊤ : MorphismProperty I').strictMap j p) :
    L.map p ≫ extApp j φ hj y = extApp j φ hj x ≫ M.map p := by
  obtain ⟨-⟩ := hp
  rw [extApp_obj j φ hj, extApp_obj j φ hj]
  exact φ.naturality _

private theorem extApp_vertical (P : E ⥤ B) (j : I' ⥤ I) {L M : I ⥤ E} (φ : j ⋙ L ⟶ j ⋙ M)
    (hj : Function.Bijective j.obj) (e : L ⋙ P = M ⋙ P)
    (hφ : ∀ a, P.map (φ.app a) = eqToHom (Functor.congr_obj e (j.obj a))) (x : I) :
    P.map (extApp j φ hj x) = eqToHom (Functor.congr_obj e x) := by
  obtain ⟨a, rfl⟩ := hj.2 x
  rw [extApp_obj j φ hj]
  exact hφ a

/-- Let `j : I' ⥤ I` be bijective on objects and `L`, `M` two functors `I ⥤ E` with the same
composite to `B`. Suppose that each arrow `n : x ⟶ y` of `I` has a family `S` of arrows `p` out of
`y` such that `p` and `n ≫ p` are images of arrows under `j`, and such that arrows
`L x ⟶ M y` with the same image in `B` are equal when they agree after each `M p`. Then a
transformation `j ⋙ L ⟶ j ⋙ M` over the identity of `B` extends uniquely along `j`,
again over the identity. -/
@[blueprint "vertical_transformation_extension"]
theorem existsUnique_vertical_extension (P : E ⥤ B) (j : I' ⥤ I) {L M : I ⥤ E}
    (hj : Function.Bijective j.obj) (e : L ⋙ P = M ⋙ P)
    (hS : ∀ {x y : I} (n : x ⟶ y), ∃ S : ∀ ⦃z : I⦄, (y ⟶ z) → Prop,
      (∀ ⦃z : I⦄ (p : y ⟶ z), S p →
        (∃ (a b : I') (ha : j.obj a = y) (hb : j.obj b = z) (f : a ⟶ b),
          p = eqToHom ha.symm ≫ j.map f ≫ eqToHom hb) ∧
        ∃ (a b : I') (ha : j.obj a = x) (hb : j.obj b = z) (f : a ⟶ b),
          n ≫ p = eqToHom ha.symm ≫ j.map f ≫ eqToHom hb) ∧
      ∀ α β : L.obj x ⟶ M.obj y, P.map α = P.map β →
        (∀ ⦃z : I⦄ (p : y ⟶ z), S p → α ≫ M.map p = β ≫ M.map p) → α = β)
    (φ : j ⋙ L ⟶ j ⋙ M)
    (hφ : ∀ a, P.map (φ.app a) = eqToHom (Functor.congr_obj e (j.obj a))) :
    ∃! ψ : L ⟶ M, Functor.whiskerLeft j ψ = φ ∧
      ∀ x, P.map (ψ.app x) = eqToHom (Functor.congr_obj e x) := by
  have hv := extApp_vertical P j φ hj e hφ
  have bridge : ∀ {x y : I} {q : x ⟶ y},
      (∃ (a b : I') (ha : j.obj a = x) (hb : j.obj b = y) (f : a ⟶ b),
        q = eqToHom ha.symm ≫ j.map f ≫ eqToHom hb) →
      (⊤ : MorphismProperty I').strictMap j q := by
    intro x y q hq
    obtain ⟨a, b, ha, hb, f, rfl⟩ := hq
    subst ha
    subst hb
    simpa using MorphismProperty.map_mem_strictMap (⊤ : MorphismProperty I') j f trivial
  refine ⟨⟨extApp j φ hj, fun x y n => ?_⟩, ⟨?_, hv⟩, ?_⟩
  · obtain ⟨S, h, sep⟩ := hS n
    refine sep _ _ ?_ fun z p hp => ?_
    · rw [P.map_comp, P.map_comp, hv, hv]
      exact (Functor.congr_hom e n =≫ _).trans (by simp)
    · obtain ⟨h₁, h₂⟩ := h p hp
      have e₁ := extApp_naturality_of_inImage j φ hj (bridge h₁)
      have e₂ := extApp_naturality_of_inImage j φ hj (bridge h₂)
      rw [Category.assoc, Category.assoc, ← e₁, ← M.map_comp, ← e₂, L.map_comp, Category.assoc]
  · ext a
    exact extApp_obj j φ hj a
  · rintro ψ ⟨rfl, -⟩
    ext x
    obtain ⟨a, rfl⟩ := hj.2 x
    exact (extApp_obj j (Functor.whiskerLeft j ψ) hj a).symm

end HodgeAtoms.Stack
