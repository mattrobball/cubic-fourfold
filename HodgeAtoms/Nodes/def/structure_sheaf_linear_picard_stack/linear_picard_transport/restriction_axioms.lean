module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.Algebra.Ring.Hom.Defs
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.fibre_axioms

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ v₁ v₂ v₃ v₄ v₅ v₆

section Square

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A₂ : Type u₃} [Category.{v₃} A₂] {B₂ : Type u₄} [Category.{v₄} B₂]
  (F : A ⥤ B) (F₂ : A₂ ⥤ B₂) (R : A ⥤ A₂) (R' : B ⥤ B₂) (θ : R ⋙ F₂ ≅ F ⋙ R')

variable {Λ : Type u₅} {Λ₂ : Type u₆} {S : Λ → A ⥤ A} {T : Λ → B ⥤ B}
  {S₂ : Λ₂ → A₂ ⥤ A₂} {T₂ : Λ₂ → B₂ ⥤ B₂}
  (α : ∀ s, S s ⋙ F ≅ F ⋙ T s) (α₂ : ∀ s, S₂ s ⋙ F₂ ≅ F₂ ⋙ T₂ s) (φ : Λ → Λ₂)
  (ρS : ∀ s, S s ⋙ R ≅ R ⋙ S₂ (φ s)) (ρT : ∀ s, T s ⋙ R' ≅ R' ⋙ T₂ (φ s))
  (hρ : ∀ s x, F₂.map ((ρS s).hom.app x) =
    θ.hom.app ((S s).obj x) ≫ R'.map ((α s).hom.app x) ≫ (ρT s).hom.app (F.obj x) ≫
      (T₂ (φ s)).map (θ.inv.app x) ≫ (α₂ (φ s)).inv.app (R.obj x))
include hρ

/-- Cancelled form of the transported restriction comparison. -/
private theorem inv_map_restriction (s : Λ) (x : A) :
    θ.inv.app ((S s).obj x) ≫ F₂.map ((ρS s).hom.app x) =
      R'.map ((α s).hom.app x) ≫ (ρT s).hom.app (F.obj x) ≫
        (T₂ (φ s)).map (θ.inv.app x) ≫ (α₂ (φ s)).inv.app (R.obj x) := by
  rw [hρ]
  exact θ.inv_hom_id_app_assoc _ _

end Square

section Scalars

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A₂ : Type u₃} [Category.{v₃} A₂] {B₂ : Type u₄} [Category.{v₄} B₂]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A₂] [MonoidalCategory B₂]
  (F : A ⥤ B) [F.Monoidal] (F₂ : A₂ ⥤ B₂) [F₂.Monoidal] [F₂.Faithful]
  (R : A ⥤ A₂) (R' : B ⥤ B₂) (θ : R ⋙ F₂ ≅ F ⋙ R')
  {Λ : Type u₅} [CommRing Λ] {Λ₂ : Type u₆} [CommRing Λ₂]
  {S : Λ → A ⥤ A} {T : Λ → B ⥤ B} {S₂ : Λ₂ → A₂ ⥤ A₂} {T₂ : Λ₂ → B₂ ⥤ B₂}
  (α : ∀ s, S s ⋙ F ≅ F ⋙ T s) (α₂ : ∀ s, S₂ s ⋙ F₂ ≅ F₂ ⋙ T₂ s) (φ : Λ →+* Λ₂)
  (ρS : ∀ s, S s ⋙ R ≅ R ⋙ S₂ (φ s)) (ρT : ∀ s, T s ⋙ R' ≅ R' ⋙ T₂ (φ s))
  (hρ : ∀ s x, F₂.map ((ρS s).hom.app x) =
    θ.hom.app ((S s).obj x) ≫ R'.map ((α s).hom.app x) ≫ (ρT s).hom.app (F.obj x) ≫
      (T₂ (φ s)).map (θ.inv.app x) ≫ (α₂ (φ s)).inv.app (R.obj x))
include hρ

omit [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A₂] [MonoidalCategory B₂]
  [F.Monoidal] [F₂.Monoidal] in
/-- The transported restriction comparison respects multiplication. -/
theorem transport_restriction_mul
    (mulS : ∀ s t, S (s * t) ≅ S t ⋙ S s) (mulT : ∀ s t, T (s * t) ≅ T t ⋙ T s)
    (hmul : ∀ s t x, F.map ((mulS s t).hom.app x) =
      (α (s * t)).hom.app x ≫ (mulT s t).hom.app (F.obj x) ≫ (T s).map ((α t).inv.app x) ≫
        (α s).inv.app ((S t).obj x))
    (mulS₂ : ∀ s t, S₂ (s * t) ≅ S₂ t ⋙ S₂ s) (mulT₂ : ∀ s t, T₂ (s * t) ≅ T₂ t ⋙ T₂ s)
    (hmul₂ : ∀ s t x, F₂.map ((mulS₂ s t).hom.app x) =
      (α₂ (s * t)).hom.app x ≫ (mulT₂ s t).hom.app (F₂.obj x) ≫
        (T₂ s).map ((α₂ t).inv.app x) ≫ (α₂ s).inv.app ((S₂ t).obj x))
    (hM : ∀ s t (p : B), (ρT (s * t)).hom.app p ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj p)) (map_mul φ s t)) ≫
        (mulT₂ (φ s) (φ t)).hom.app (R'.obj p) =
      R'.map ((mulT s t).hom.app p) ≫ (ρT s).hom.app ((T t).obj p) ≫
        (T₂ (φ s)).map ((ρT t).hom.app p))
    (s t : Λ) (x : A) :
    (ρS (s * t)).hom.app x ≫
        eqToHom (congrArg (fun a => (S₂ a).obj (R.obj x)) (map_mul φ s t)) ≫
        (mulS₂ (φ s) (φ t)).hom.app (R.obj x) =
      R.map ((mulS s t).hom.app x) ≫ (ρS s).hom.app ((S t).obj x) ≫
        (S₂ (φ s)).map ((ρS t).hom.app x) := by
  apply F₂.map_injective
  have hn : (T₂ (φ (s * t))).map (θ.inv.app x) ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (F₂.obj (R.obj x))) (map_mul φ s t)) ≫
        (mulT₂ (φ s) (φ t)).hom.app (F₂.obj (R.obj x)) =
      eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj (F.obj x))) (map_mul φ s t)) ≫
        (mulT₂ (φ s) (φ t)).hom.app (R'.obj (F.obj x)) ≫
        (T₂ (φ s)).map ((T₂ (φ t)).map (θ.inv.app x)) := by
    rw [← Category.assoc, eqToHom_naturality (fun c => (T₂ c).map _) (map_mul φ s t), Category.assoc]
    exact congrArg _ ((mulT₂ (φ s) (φ t)).hom.naturality (θ.inv.app x))
  have hl : F₂.map ((ρS (s * t)).hom.app x ≫
        eqToHom (congrArg (fun a => (S₂ a).obj (R.obj x)) (map_mul φ s t)) ≫
        (mulS₂ (φ s) (φ t)).hom.app (R.obj x)) =
      θ.hom.app ((S (s * t)).obj x) ≫ R'.map ((α (s * t)).hom.app x) ≫
        (ρT (s * t)).hom.app (F.obj x) ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj (F.obj x))) (map_mul φ s t)) ≫
        (mulT₂ (φ s) (φ t)).hom.app (R'.obj (F.obj x)) ≫
        (T₂ (φ s)).map ((T₂ (φ t)).map (θ.inv.app x) ≫ (α₂ (φ t)).inv.app (R.obj x)) ≫
        (α₂ (φ s)).inv.app ((S₂ (φ t)).obj (R.obj x)) := by
    rw [F₂.map_comp, F₂.map_comp, hρ, map_scalar_eqToHom F₂ α₂ (map_mul φ s t), hmul₂]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [reassoc_of% hn]
    rw [(T₂ (φ s)).map_comp]
    simp only [Category.assoc]
  have h1 : F.map ((mulS s t).hom.app x) ≫ (α s).hom.app ((S t).obj x) =
      (α (s * t)).hom.app x ≫ (mulT s t).hom.app (F.obj x) ≫ (T s).map ((α t).inv.app x) := by
    rw [hmul]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
  have hr : F₂.map (R.map ((mulS s t).hom.app x) ≫ (ρS s).hom.app ((S t).obj x) ≫
        (S₂ (φ s)).map ((ρS t).hom.app x)) =
      θ.hom.app ((S (s * t)).obj x) ≫ R'.map ((α (s * t)).hom.app x) ≫
        R'.map ((mulT s t).hom.app (F.obj x)) ≫ (ρT s).hom.app ((T t).obj (F.obj x)) ≫
        (T₂ (φ s)).map ((ρT t).hom.app (F.obj x)) ≫
        (T₂ (φ s)).map ((T₂ (φ t)).map (θ.inv.app x) ≫ (α₂ (φ t)).inv.app (R.obj x)) ≫
        (α₂ (φ s)).inv.app ((S₂ (φ t)).obj (R.obj x)) := by
    have h2 : (T₂ (φ s)).map (θ.inv.app ((S t).obj x)) ≫
          (T₂ (φ s)).map (F₂.map ((ρS t).hom.app x)) =
        (T₂ (φ s)).map (R'.map ((α t).hom.app x)) ≫ (T₂ (φ s)).map ((ρT t).hom.app (F.obj x)) ≫
          (T₂ (φ s)).map ((T₂ (φ t)).map (θ.inv.app x) ≫ (α₂ (φ t)).inv.app (R.obj x)) := by
      rw [← Functor.map_comp, inv_map_restriction F F₂ R R' θ α α₂ φ ρS ρT hρ]
      simp only [Functor.map_comp]
    have h3 : R'.map ((T s).map ((α t).inv.app x)) ≫ (ρT s).hom.app (F.obj ((S t).obj x)) =
        (ρT s).hom.app ((T t).obj (F.obj x)) ≫ (T₂ (φ s)).map (R'.map ((α t).inv.app x)) :=
      (ρT s).hom.naturality ((α t).inv.app x)
    have h4 : (T₂ (φ s)).map (R'.map ((α t).inv.app x)) ≫
        (T₂ (φ s)).map (R'.map ((α t).hom.app x)) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      erw [(α t).inv_hom_id_app, R'.map_id, Functor.map_id]
    rw [F₂.map_comp, F₂.map_comp, map_square_map θ, hρ,
      map_square_map (α₂ (φ s))]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    erw [θ.inv_hom_id_app_assoc]
    rw [← R'.map_comp_assoc, h1, R'.map_comp, R'.map_comp]
    simp only [Category.assoc]
    erw [reassoc_of% h3, reassoc_of% h2, reassoc_of% h4]
    rfl
  rw [hl, hr, reassoc_of% (hM s t (F.obj x))]

/-- The transported restriction comparison respects addition. -/
theorem transport_restriction_add [R.Monoidal] [R'.Monoidal] [NatTrans.IsMonoidal θ.hom]
    (addS : ∀ s t, S (s + t) ≅ S s ⊗ S t) (addT : ∀ s t, T (s + t) ≅ T s ⊗ T t)
    (hadd : ∀ s t x, F.map ((addS s t).hom.app x) =
      (α (s + t)).hom.app x ≫ (addT s t).hom.app (F.obj x) ≫
        ((α s).inv.app x ⊗ₘ (α t).inv.app x) ≫ μ F ((S s).obj x) ((S t).obj x))
    (addS₂ : ∀ s t, S₂ (s + t) ≅ S₂ s ⊗ S₂ t) (addT₂ : ∀ s t, T₂ (s + t) ≅ T₂ s ⊗ T₂ t)
    (hadd₂ : ∀ s t x, F₂.map ((addS₂ s t).hom.app x) =
      (α₂ (s + t)).hom.app x ≫ (addT₂ s t).hom.app (F₂.obj x) ≫
        ((α₂ s).inv.app x ⊗ₘ (α₂ t).inv.app x) ≫ μ F₂ ((S₂ s).obj x) ((S₂ t).obj x))
    (hM : ∀ s t (p : B), (ρT (s + t)).hom.app p ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj p)) (map_add φ s t)) ≫
        (addT₂ (φ s) (φ t)).hom.app (R'.obj p) =
      R'.map ((addT s t).hom.app p) ≫ δ R' ((T s).obj p) ((T t).obj p) ≫
        ((ρT s).hom.app p ⊗ₘ (ρT t).hom.app p))
    (s t : Λ) (x : A) :
    (ρS (s + t)).hom.app x ≫
        eqToHom (congrArg (fun a => (S₂ a).obj (R.obj x)) (map_add φ s t)) ≫
        (addS₂ (φ s) (φ t)).hom.app (R.obj x) =
      R.map ((addS s t).hom.app x) ≫ δ R ((S s).obj x) ((S t).obj x) ≫
        ((ρS s).hom.app x ⊗ₘ (ρS t).hom.app x) := by
  apply F₂.map_injective
  apply (cancel_mono (Functor.Monoidal.μIso F₂ ((S₂ (φ s)).obj (R.obj x))
    ((S₂ (φ t)).obj (R.obj x))).inv).mp
  simp only [Functor.Monoidal.μIso_inv]
  have hδ : ∀ a b : A, F₂.map (δ R a b) ≫ δ F₂ (R.obj a) (R.obj b) =
      θ.hom.app (a ⊗ b) ≫ R'.map (δ F a b) ≫ δ R' (F.obj a) (F.obj b) ≫
        (θ.inv.app a ⊗ₘ θ.inv.app b) := by
    intro a b
    have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) a b
    have h' : θ.hom.app (a ⊗ b) ≫ δ (F ⋙ R') a b =
        δ (R ⋙ F₂) a b ≫ (θ.hom.app a ⊗ₘ θ.hom.app b) := by
      apply (cancel_epi (Functor.Monoidal.μIso (R ⋙ F₂) a b).hom).mp
      simp only [Functor.Monoidal.μIso_hom]
      rw [reassoc_of% h, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc]
      exact Category.comp_id _
    simp only [Functor.OplaxMonoidal.comp_δ] at h'
    erw [reassoc_of% h', tensorHom_comp_tensorHom, θ.hom_inv_id_app, θ.hom_inv_id_app,
      id_tensorHom_id, Category.comp_id]
  have hn : (T₂ (φ (s + t))).map (θ.inv.app x) ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (F₂.obj (R.obj x))) (map_add φ s t)) ≫
        (addT₂ (φ s) (φ t)).hom.app (F₂.obj (R.obj x)) =
      eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj (F.obj x))) (map_add φ s t)) ≫
        (addT₂ (φ s) (φ t)).hom.app (R'.obj (F.obj x)) ≫
        ((T₂ (φ s)).map (θ.inv.app x) ⊗ₘ (T₂ (φ t)).map (θ.inv.app x)) := by
    have h := (addT₂ (φ s) (φ t)).hom.naturality (θ.inv.app x)
    rw [Monoidal.tensorObj_map] at h
    rw [← Category.assoc, eqToHom_naturality (fun c => (T₂ c).map _) (map_add φ s t), Category.assoc]
    exact congrArg _ h
  have hl : F₂.map ((ρS (s + t)).hom.app x ≫
        eqToHom (congrArg (fun a => (S₂ a).obj (R.obj x)) (map_add φ s t)) ≫
        (addS₂ (φ s) (φ t)).hom.app (R.obj x)) ≫
        δ F₂ ((S₂ (φ s)).obj (R.obj x)) ((S₂ (φ t)).obj (R.obj x)) =
      θ.hom.app ((S (s + t)).obj x) ≫ R'.map ((α (s + t)).hom.app x) ≫
        (ρT (s + t)).hom.app (F.obj x) ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj (F.obj x))) (map_add φ s t)) ≫
        (addT₂ (φ s) (φ t)).hom.app (R'.obj (F.obj x)) ≫
        (((T₂ (φ s)).map (θ.inv.app x) ≫ (α₂ (φ s)).inv.app (R.obj x)) ⊗ₘ
          ((T₂ (φ t)).map (θ.inv.app x) ≫ (α₂ (φ t)).inv.app (R.obj x))) := by
    rw [F₂.map_comp, F₂.map_comp, hρ, map_scalar_eqToHom F₂ α₂ (map_add φ s t), hadd₂]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [Functor.Monoidal.μ_δ, Category.comp_id, reassoc_of% hn, tensorHom_comp_tensorHom]
  have h1 : F.map ((addS s t).hom.app x) ≫ δ F ((S s).obj x) ((S t).obj x) =
      (α (s + t)).hom.app x ≫ (addT s t).hom.app (F.obj x) ≫
        ((α s).inv.app x ⊗ₘ (α t).inv.app x) := by
    rw [hadd]
    simp only [Category.assoc, Functor.Monoidal.μ_δ]
    erw [Category.comp_id]
  have hr : F₂.map (R.map ((addS s t).hom.app x) ≫ δ R ((S s).obj x) ((S t).obj x) ≫
          ((ρS s).hom.app x ⊗ₘ (ρS t).hom.app x)) ≫
        δ F₂ ((S₂ (φ s)).obj (R.obj x)) ((S₂ (φ t)).obj (R.obj x)) =
      θ.hom.app ((S (s + t)).obj x) ≫ R'.map ((α (s + t)).hom.app x) ≫
        R'.map ((addT s t).hom.app (F.obj x)) ≫
        δ R' ((T s).obj (F.obj x)) ((T t).obj (F.obj x)) ≫
        (((ρT s).hom.app (F.obj x) ≫ (T₂ (φ s)).map (θ.inv.app x) ≫
            (α₂ (φ s)).inv.app (R.obj x)) ⊗ₘ
          ((ρT t).hom.app (F.obj x) ≫ (T₂ (φ t)).map (θ.inv.app x) ≫
            (α₂ (φ t)).inv.app (R.obj x))) := by
    have hm : F₂.map ((ρS s).hom.app x ⊗ₘ (ρS t).hom.app x) ≫
          δ F₂ ((S₂ (φ s)).obj (R.obj x)) ((S₂ (φ t)).obj (R.obj x)) =
        δ F₂ (R.obj ((S s).obj x)) (R.obj ((S t).obj x)) ≫
          (F₂.map ((ρS s).hom.app x) ⊗ₘ F₂.map ((ρS t).hom.app x)) := by
      erw [Functor.Monoidal.map_tensor]
      simp only [Category.assoc]
      erw [Functor.Monoidal.μ_δ, Category.comp_id]
      rfl
    have hc : ∀ u : Λ, R'.map ((α u).inv.app x) ≫ θ.inv.app ((S u).obj x) ≫
        F₂.map ((ρS u).hom.app x) =
        (ρT u).hom.app (F.obj x) ≫ (T₂ (φ u)).map (θ.inv.app x) ≫
          (α₂ (φ u)).inv.app (R.obj x) := by
      intro u
      rw [inv_map_restriction F F₂ R R' θ α α₂ φ ρS ρT hρ]
      erw [← R'.map_comp_assoc, (α u).inv_hom_id_app, R'.map_id, Category.id_comp]
    rw [F₂.map_comp, F₂.map_comp]
    simp only [Category.assoc]
    erw [hm, reassoc_of% hδ, map_square_map θ]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [θ.inv_hom_id_app_assoc]
    erw [← R'.map_comp_assoc, h1, R'.map_comp, R'.map_comp]
    simp only [Category.assoc]
    erw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom]
    erw [hc, hc]
  erw [hl, hr, reassoc_of% (hM s t (F.obj x)), tensorHom_comp_tensorHom]

omit [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A₂] [MonoidalCategory B₂]
  [F.Monoidal] [F₂.Monoidal] in
/-- The transported restriction comparison respects the unit scalar. -/
theorem transport_restriction_one
    (oneS : S 1 ≅ 𝟭 A) (oneT : T 1 ≅ 𝟭 B)
    (hone : ∀ x, F.map (oneS.hom.app x) = (α 1).hom.app x ≫ oneT.hom.app (F.obj x))
    (oneS₂ : S₂ 1 ≅ 𝟭 A₂) (oneT₂ : T₂ 1 ≅ 𝟭 B₂)
    (hone₂ : ∀ x, F₂.map (oneS₂.hom.app x) = (α₂ 1).hom.app x ≫ oneT₂.hom.app (F₂.obj x))
    (hM : ∀ p : B, (ρT 1).hom.app p ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj p)) (map_one φ)) ≫
        oneT₂.hom.app (R'.obj p) = R'.map (oneT.hom.app p))
    (x : A) :
    (ρS 1).hom.app x ≫
        eqToHom (congrArg (fun a => (S₂ a).obj (R.obj x)) (map_one φ)) ≫
        oneS₂.hom.app (R.obj x) = R.map (oneS.hom.app x) := by
  apply F₂.map_injective
  have hn : (T₂ (φ 1)).map (θ.inv.app x) ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (F₂.obj (R.obj x))) (map_one φ)) ≫
        oneT₂.hom.app (F₂.obj (R.obj x)) =
      eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj (F.obj x))) (map_one φ)) ≫
        oneT₂.hom.app (R'.obj (F.obj x)) ≫ θ.inv.app x := by
    rw [← Category.assoc, eqToHom_naturality (fun c => (T₂ c).map _) (map_one φ), Category.assoc]
    exact congrArg _ (oneT₂.hom.naturality (θ.inv.app x))
  rw [F₂.map_comp, F₂.map_comp, hρ, map_scalar_eqToHom F₂ α₂ (map_one φ), hone₂,
    map_square_map θ, hone, R'.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [hn, reassoc_of% (hM (F.obj x))]
  rfl

/-- The transported restriction comparison respects the zero scalar. -/
theorem transport_restriction_zero [R.Monoidal] [R'.Monoidal] [NatTrans.IsMonoidal θ.hom]
    (zeroS : S 0 ≅ 𝟙_ (A ⥤ A)) (zeroT : T 0 ≅ 𝟙_ (B ⥤ B))
    (hzero : ∀ x, F.map (zeroS.hom.app x) =
      (α 0).hom.app x ≫ zeroT.hom.app (F.obj x) ≫ ε F)
    (zeroS₂ : S₂ 0 ≅ 𝟙_ (A₂ ⥤ A₂)) (zeroT₂ : T₂ 0 ≅ 𝟙_ (B₂ ⥤ B₂))
    (hzero₂ : ∀ x, F₂.map (zeroS₂.hom.app x) =
      (α₂ 0).hom.app x ≫ zeroT₂.hom.app (F₂.obj x) ≫ ε F₂)
    (hM : ∀ p : B, (ρT 0).hom.app p ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj p)) (map_zero φ)) ≫
        zeroT₂.hom.app (R'.obj p) = R'.map (zeroT.hom.app p) ≫ η R')
    (x : A) :
    (ρS 0).hom.app x ≫
        eqToHom (congrArg (fun a => (S₂ a).obj (R.obj x)) (map_zero φ)) ≫
        zeroS₂.hom.app (R.obj x) = R.map (zeroS.hom.app x) ≫ η R := by
  apply F₂.map_injective
  have hn : (T₂ (φ 0)).map (θ.inv.app x) ≫
        eqToHom (congrArg (fun a => (T₂ a).obj (F₂.obj (R.obj x))) (map_zero φ)) ≫
        zeroT₂.hom.app (F₂.obj (R.obj x)) =
      eqToHom (congrArg (fun a => (T₂ a).obj (R'.obj (F.obj x))) (map_zero φ)) ≫
        zeroT₂.hom.app (R'.obj (F.obj x)) := by
    rw [← Category.assoc, eqToHom_naturality (fun c => (T₂ c).map _) (map_zero φ), Category.assoc]
    exact congrArg _ ((zeroT₂.hom.naturality (θ.inv.app x)).trans (Category.comp_id _))
  have hη : θ.inv.app (𝟙_ A) ≫ F₂.map (η R) = R'.map (η F) ≫ η R' ≫ ε F₂ := by
    have h := NatTrans.IsMonoidal.unit (τ := θ.hom)
    have h' : θ.hom.app (𝟙_ A) ≫ η (F ⋙ R') = η (R ⋙ F₂) := by
      apply (cancel_epi (Functor.Monoidal.εIso (R ⋙ F₂)).hom).mp
      simp only [Functor.Monoidal.εIso_hom]
      rw [reassoc_of% h, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
    simp only [Functor.OplaxMonoidal.comp_η] at h'
    have h'' : F₂.map (η R) = θ.hom.app (𝟙_ A) ≫ R'.map (η F) ≫ η R' ≫ ε F₂ := by
      erw [reassoc_of% h', Functor.Monoidal.η_ε, Category.comp_id]
    rw [h'']
    exact θ.inv_hom_id_app_assoc _ _
  have h1 : F.map (zeroS.hom.app x) ≫ η F = (α 0).hom.app x ≫ zeroT.hom.app (F.obj x) := by
    rw [hzero]
    simp only [Category.assoc, Functor.Monoidal.ε_η]
    erw [Category.comp_id]
  have hr : F₂.map (R.map (zeroS.hom.app x) ≫ η R) =
      θ.hom.app ((S 0).obj x) ≫ R'.map ((α 0).hom.app x) ≫
        R'.map (zeroT.hom.app (F.obj x)) ≫ η R' ≫ ε F₂ := by
    rw [F₂.map_comp, map_square_map θ]
    simp only [Category.assoc]
    erw [hη, ← R'.map_comp_assoc, h1, R'.map_comp]
    simp only [Category.assoc]
  rw [hr, F₂.map_comp, F₂.map_comp, hρ, map_scalar_eqToHom F₂ α₂ (map_zero φ), hzero₂]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [reassoc_of% hn, reassoc_of% (hM (F.obj x))]

end Scalars

section Identity

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  (F : A ⥤ B) [F.Faithful] (R : A ⥤ A) (R' : B ⥤ B) (θ : R ⋙ F ≅ F ⋙ R')
  {Λ : Type u₅} [CommRing Λ] {S : Λ → A ⥤ A} {T : Λ → B ⥤ B}
  (α : ∀ s, S s ⋙ F ≅ F ⋙ T s) (φ : Λ → Λ)
  (ρS : ∀ s, S s ⋙ R ≅ R ⋙ S (φ s)) (ρT : ∀ s, T s ⋙ R' ≅ R' ⋙ T (φ s))
  (hρ : ∀ s x, F.map ((ρS s).hom.app x) =
    θ.hom.app ((S s).obj x) ≫ R'.map ((α s).hom.app x) ≫ (ρT s).hom.app (F.obj x) ≫
      (T (φ s)).map (θ.inv.app x) ≫ (α (φ s)).inv.app (R.obj x))
include hρ

omit [CommRing Λ] in
/-- The transported restriction comparison along an identity. -/
theorem transport_restriction_id (p : R ⟶ 𝟭 A) (q : R' ⟶ 𝟭 B)
    (hθ : ∀ x, F.map (p.app x) = θ.hom.app x ≫ q.app (F.obj x))
    (s : Λ) (h : φ s = s)
    (hM : ∀ y : B, (ρT s).hom.app y ≫ eqToHom (congrArg (fun a => (T a).obj (R'.obj y)) h) ≫
        (T s).map (q.app y) = q.app ((T s).obj y))
    (x : A) :
    (ρS s).hom.app x ≫ eqToHom (congrArg (fun a => (S a).obj (R.obj x)) h) ≫
        (S s).map (p.app x) = p.app ((S s).obj x) := by
  apply F.map_injective
  have h1 : θ.inv.app x ≫ F.map (p.app x) = q.app (F.obj x) := by
    rw [hθ]
    exact θ.inv_hom_id_app_assoc _ _
  have hn : (T (φ s)).map (θ.inv.app x) ≫
        eqToHom (congrArg (fun a => (T a).obj (F.obj (R.obj x))) h) =
      eqToHom (congrArg (fun a => (T a).obj (R'.obj (F.obj x))) h) ≫
        (T s).map (θ.inv.app x) := eqToHom_naturality (fun c => (T c).map _) h
  have h2 : (T s).map (θ.inv.app x) ≫ (T s).map (F.map (p.app x)) =
      (T s).map (q.app (F.obj x)) := by
    rw [← Functor.map_comp, h1]
  have hq : R'.map ((α s).hom.app x) ≫ q.app ((T s).obj (F.obj x)) =
      q.app (F.obj ((S s).obj x)) ≫ (α s).hom.app x :=
    q.naturality ((α s).hom.app x)
  rw [F.map_comp, F.map_comp, hρ, map_scalar_eqToHom F α h, map_square_map (α s)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [reassoc_of% hn, reassoc_of% h2, reassoc_of% (hM (F.obj x)), reassoc_of% hq,
    (α s).hom_inv_id_app, Category.comp_id]
  exact (hθ _).symm

end Identity

section Composition

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A₂ : Type u₃} [Category.{v₃} A₂] {B₂ : Type u₄} [Category.{v₄} B₂]
  {A₃ : Type u₇} [Category.{v₅} A₃] {B₃ : Type u₈} [Category.{v₆} B₃]
  (F : A ⥤ B) (F₂ : A₂ ⥤ B₂) (F₃ : A₃ ⥤ B₃) [F₃.Faithful]
  (R₁ : A ⥤ A₂) (R₁' : B ⥤ B₂) (θ₁ : R₁ ⋙ F₂ ≅ F ⋙ R₁')
  (R₂ : A₂ ⥤ A₃) (R₂' : B₂ ⥤ B₃) (θ₂ : R₂ ⋙ F₃ ≅ F₂ ⋙ R₂')
  (R₃ : A ⥤ A₃) (R₃' : B ⥤ B₃) (θ₃ : R₃ ⋙ F₃ ≅ F ⋙ R₃')
  {Λ : Type u₅} [CommRing Λ] {Λ₂ : Type u₆} [CommRing Λ₂] {Λ₃ : Type u₉} [CommRing Λ₃]
  {S : Λ → A ⥤ A} {T : Λ → B ⥤ B} {S₂ : Λ₂ → A₂ ⥤ A₂} {T₂ : Λ₂ → B₂ ⥤ B₂}
  {S₃ : Λ₃ → A₃ ⥤ A₃} {T₃ : Λ₃ → B₃ ⥤ B₃}
  (α : ∀ s, S s ⋙ F ≅ F ⋙ T s) (α₂ : ∀ s, S₂ s ⋙ F₂ ≅ F₂ ⋙ T₂ s)
  (α₃ : ∀ s, S₃ s ⋙ F₃ ≅ F₃ ⋙ T₃ s)
  (φ₁ : Λ → Λ₂) (φ₂ : Λ₂ → Λ₃) (φ₃ : Λ → Λ₃)
  (ρS₁ : ∀ s, S s ⋙ R₁ ≅ R₁ ⋙ S₂ (φ₁ s)) (ρT₁ : ∀ s, T s ⋙ R₁' ≅ R₁' ⋙ T₂ (φ₁ s))
  (hρ₁ : ∀ s x, F₂.map ((ρS₁ s).hom.app x) =
    θ₁.hom.app ((S s).obj x) ≫ R₁'.map ((α s).hom.app x) ≫ (ρT₁ s).hom.app (F.obj x) ≫
      (T₂ (φ₁ s)).map (θ₁.inv.app x) ≫ (α₂ (φ₁ s)).inv.app (R₁.obj x))
  (ρS₂ : ∀ s, S₂ s ⋙ R₂ ≅ R₂ ⋙ S₃ (φ₂ s)) (ρT₂ : ∀ s, T₂ s ⋙ R₂' ≅ R₂' ⋙ T₃ (φ₂ s))
  (hρ₂ : ∀ s x, F₃.map ((ρS₂ s).hom.app x) =
    θ₂.hom.app ((S₂ s).obj x) ≫ R₂'.map ((α₂ s).hom.app x) ≫ (ρT₂ s).hom.app (F₂.obj x) ≫
      (T₃ (φ₂ s)).map (θ₂.inv.app x) ≫ (α₃ (φ₂ s)).inv.app (R₂.obj x))
  (ρS₃ : ∀ s, S s ⋙ R₃ ≅ R₃ ⋙ S₃ (φ₃ s)) (ρT₃ : ∀ s, T s ⋙ R₃' ≅ R₃' ⋙ T₃ (φ₃ s))
  (hρ₃ : ∀ s x, F₃.map ((ρS₃ s).hom.app x) =
    θ₃.hom.app ((S s).obj x) ≫ R₃'.map ((α s).hom.app x) ≫ (ρT₃ s).hom.app (F.obj x) ≫
      (T₃ (φ₃ s)).map (θ₃.inv.app x) ≫ (α₃ (φ₃ s)).inv.app (R₃.obj x))
include hρ₁ hρ₂ hρ₃

omit [CommRing Λ] [CommRing Λ₂] [CommRing Λ₃] in
/-- The transported restriction comparison along a composition. -/
theorem transport_restriction_comp (p : R₃ ⟶ R₁ ⋙ R₂) (q : R₃' ⟶ R₁' ⋙ R₂')
    (hθ : ∀ x, F₃.map (p.app x) ≫ θ₂.hom.app (R₁.obj x) ≫ R₂'.map (θ₁.hom.app x) =
      θ₃.hom.app x ≫ q.app (F.obj x))
    (s : Λ) (h : φ₃ s = φ₂ (φ₁ s))
    (hM : ∀ y : B, (ρT₃ s).hom.app y ≫
        eqToHom (congrArg (fun a => (T₃ a).obj (R₃'.obj y)) h) ≫
        (T₃ (φ₂ (φ₁ s))).map (q.app y) =
      q.app ((T s).obj y) ≫ R₂'.map ((ρT₁ s).hom.app y) ≫
        (ρT₂ (φ₁ s)).hom.app (R₁'.obj y))
    (x : A) :
    (ρS₃ s).hom.app x ≫ eqToHom (congrArg (fun a => (S₃ a).obj (R₃.obj x)) h) ≫
        (S₃ (φ₂ (φ₁ s))).map (p.app x) =
      p.app ((S s).obj x) ≫ R₂.map ((ρS₁ s).hom.app x) ≫
        (ρS₂ (φ₁ s)).hom.app (R₁.obj x) := by
  apply F₃.map_injective
  have hp : ∀ z : A, F₃.map (p.app z) =
      θ₃.hom.app z ≫ q.app (F.obj z) ≫ R₂'.map (θ₁.inv.app z) ≫ θ₂.inv.app (R₁.obj z) := by
    intro z
    rw [← reassoc_of% (hθ z)]
    erw [← R₂'.map_comp_assoc, θ₁.hom_inv_id_app, R₂'.map_id, Category.id_comp,
      θ₂.hom_inv_id_app, Category.comp_id]
  have h1 : θ₃.inv.app x ≫ F₃.map (p.app x) =
      q.app (F.obj x) ≫ R₂'.map (θ₁.inv.app x) ≫ θ₂.inv.app (R₁.obj x) := by
    rw [hp]
    exact θ₃.inv_hom_id_app_assoc _ _
  set w := R₂'.map (θ₁.inv.app x) ≫ θ₂.inv.app (R₁.obj x) with hw
  have hn : (T₃ (φ₃ s)).map (θ₃.inv.app x) ≫
        eqToHom (congrArg (fun a => (T₃ a).obj (F₃.obj (R₃.obj x))) h) =
      eqToHom (congrArg (fun a => (T₃ a).obj (R₃'.obj (F.obj x))) h) ≫
        (T₃ (φ₂ (φ₁ s))).map (θ₃.inv.app x) := eqToHom_naturality (fun c => (T₃ c).map _) h
  have h2 : (T₃ (φ₂ (φ₁ s))).map (θ₃.inv.app x) ≫
        (T₃ (φ₂ (φ₁ s))).map (F₃.map (p.app x)) =
      (T₃ (φ₂ (φ₁ s))).map (q.app (F.obj x)) ≫ (T₃ (φ₂ (φ₁ s))).map w := by
    rw [← Functor.map_comp, h1, Functor.map_comp]
  have hl : F₃.map ((ρS₃ s).hom.app x ≫
        eqToHom (congrArg (fun a => (S₃ a).obj (R₃.obj x)) h) ≫
        (S₃ (φ₂ (φ₁ s))).map (p.app x)) =
      θ₃.hom.app ((S s).obj x) ≫ R₃'.map ((α s).hom.app x) ≫ (ρT₃ s).hom.app (F.obj x) ≫
        eqToHom (congrArg (fun a => (T₃ a).obj (R₃'.obj (F.obj x))) h) ≫
        (T₃ (φ₂ (φ₁ s))).map (q.app (F.obj x)) ≫ (T₃ (φ₂ (φ₁ s))).map w ≫
        (α₃ (φ₂ (φ₁ s))).inv.app (R₂.obj (R₁.obj x)) := by
    rw [F₃.map_comp, F₃.map_comp, hρ₃, map_scalar_eqToHom F₃ α₃ h,
      map_square_map (α₃ (φ₂ (φ₁ s)))]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [reassoc_of% hn, reassoc_of% h2]
    rfl
  have h3 : R₂'.map (θ₁.inv.app ((S s).obj x)) ≫ R₂'.map (F₂.map ((ρS₁ s).hom.app x)) ≫
        R₂'.map ((α₂ (φ₁ s)).hom.app (R₁.obj x)) =
      R₂'.map (R₁'.map ((α s).hom.app x)) ≫ R₂'.map ((ρT₁ s).hom.app (F.obj x)) ≫
        R₂'.map ((T₂ (φ₁ s)).map (θ₁.inv.app x)) := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      reassoc_of% (inv_map_restriction F F₂ R₁ R₁' θ₁ α α₂ φ₁ ρS₁ ρT₁ hρ₁ s x)]
    erw [(α₂ (φ₁ s)).inv_hom_id_app, Category.comp_id]
    simp only [Functor.map_comp]
  have h4 : R₂'.map ((T₂ (φ₁ s)).map (θ₁.inv.app x)) ≫
        (ρT₂ (φ₁ s)).hom.app (F₂.obj (R₁.obj x)) =
      (ρT₂ (φ₁ s)).hom.app (R₁'.obj (F.obj x)) ≫
        (T₃ (φ₂ (φ₁ s))).map (R₂'.map (θ₁.inv.app x)) :=
    (ρT₂ (φ₁ s)).hom.naturality (θ₁.inv.app x)
  have h5 : q.app (F.obj ((S s).obj x)) ≫ R₂'.map (R₁'.map ((α s).hom.app x)) =
      R₃'.map ((α s).hom.app x) ≫ q.app ((T s).obj (F.obj x)) :=
    (q.naturality ((α s).hom.app x)).symm
  have hr : F₃.map (p.app ((S s).obj x) ≫ R₂.map ((ρS₁ s).hom.app x) ≫
        (ρS₂ (φ₁ s)).hom.app (R₁.obj x)) =
      θ₃.hom.app ((S s).obj x) ≫ R₃'.map ((α s).hom.app x) ≫ q.app ((T s).obj (F.obj x)) ≫
        R₂'.map ((ρT₁ s).hom.app (F.obj x)) ≫
        (ρT₂ (φ₁ s)).hom.app (R₁'.obj (F.obj x)) ≫ (T₃ (φ₂ (φ₁ s))).map w ≫
        (α₃ (φ₂ (φ₁ s))).inv.app (R₂.obj (R₁.obj x)) := by
    rw [F₃.map_comp, F₃.map_comp, hp, map_square_map θ₂, hρ₂, hw,
      Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [θ₂.inv_hom_id_app_assoc, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5]
  rw [hl, hr, reassoc_of% (hM (F.obj x))]

end Composition

end HodgeAtoms.Stack

end
