module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

public section

set_option autoImplicit false

open CategoryTheory Limits

namespace HodgeAtoms

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (F : A ⥤ B) [F.Additive]

/-- A right exact functor that kills the cokernel of a map sends the map to an epimorphism. -/
theorem epi_map_of_isZero_map_cokernel [PreservesFiniteColimits F] {M N : A} (f : M ⟶ N)
    (h : IsZero (F.obj (cokernel f))) : Epi (F.map f) :=
  Preadditive.epi_of_isZero_cokernel _ (h.of_iso (PreservesCokernel.iso F f).symm)

/-- A right exact functor that sends a map to an epimorphism kills its cokernel. -/
theorem isZero_map_cokernel_of_epi_map [PreservesFiniteColimits F] {M N : A} (f : M ⟶ N)
    (h : Epi (F.map f)) : IsZero (F.obj (cokernel f)) :=
  (isZero_cokernel_of_epi (F.map f)).of_iso (PreservesCokernel.iso F f)

/-- An additive functor kills a direct sum exactly when it kills both summands. -/
theorem isZero_map_biprod_iff (M N : A) :
    IsZero (F.obj (M ⊞ N)) ↔ IsZero (F.obj M) ∧ IsZero (F.obj N) := by
  constructor
  · intro h
    refine ⟨(IsZero.iff_id_eq_zero _).2 ?_, (IsZero.iff_id_eq_zero _).2 ?_⟩
    · rw [← F.map_id, ← biprod.inl_fst (X := M) (Y := N), F.map_comp, h.eq_zero_of_tgt (F.map biprod.inl),
        zero_comp]
    · rw [← F.map_id, ← biprod.inr_snd (X := M) (Y := N), F.map_comp, h.eq_zero_of_tgt (F.map biprod.inr),
        zero_comp]
  · rintro ⟨hM, hN⟩
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
      hM.eq_zero_of_tgt (F.map biprod.fst), hN.eq_zero_of_tgt (F.map biprod.snd), zero_comp, zero_comp,
      add_zero]

/-- Let `F` send two maps to epimorphisms and an endomorphism `s` of their source to `0` or `1`. Then `F`
sends the map `f₀ + s (f₁ - f₀)` to an epimorphism. -/
theorem epi_map_step {M N : A} (f₀ f₁ : M ⟶ N) (s : M ⟶ M) (hs : F.map s = 0 ∨ F.map s = 𝟙 _)
    (h₀ : Epi (F.map f₀)) (h₁ : Epi (F.map f₁)) : Epi (F.map (f₀ + s ≫ (f₁ - f₀))) := by
  rw [F.map_add, F.map_comp, F.map_sub]
  rcases hs with hs | hs
  · rwa [hs, zero_comp, add_zero]
  · rwa [hs, Category.id_comp, add_sub_cancel]

/-- An additive functor `H` sends `f₀ + s (f₁ - f₀)` to the same expression in the images. -/
theorem map_step {T : Type u₁} [Category.{v₁} T] [Preadditive T] (H : T ⥤ B) [H.Additive] {M N : T}
    (f₀ f₁ : M ⟶ N) (s : M ⟶ M) :
    H.map (f₀ + s ≫ (f₁ - f₀)) = H.map f₀ + H.map s ≫ (H.map f₁ - H.map f₀) := by
  rw [H.map_add, H.map_comp, H.map_sub]

omit [Abelian B] in
/-- If `a` is invertible, `b` is an epimorphism with the same ends, and every epimorphic endomorphism of an
object isomorphic to the source is invertible, then `b` is invertible. -/
theorem isIso_of_epi_of_isIso {M N R : B} (a b : M ⟶ N) (ha : IsIso a) (hb : Epi b) (κ : M ≅ R)
    (h : ∀ f : R ⟶ R, Epi f → IsIso f) : IsIso b := by
  have h1 : IsIso (κ.inv ≫ (b ≫ inv a) ≫ κ.hom) := h _ inferInstance
  have h2 : IsIso (b ≫ inv a) := by
    have e : b ≫ inv a = κ.hom ≫ (κ.inv ≫ (b ≫ inv a) ≫ κ.hom) ≫ κ.inv := by simp
    rw [e]; infer_instance
  have e : b = (b ≫ inv a) ≫ a := by simp
  rw [e]; infer_instance

end HodgeAtoms
