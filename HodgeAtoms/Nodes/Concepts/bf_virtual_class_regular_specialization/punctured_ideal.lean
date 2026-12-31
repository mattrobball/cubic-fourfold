module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms.Stack

/-- Agreement of two affine closed subschemes on all tests off a
parameter identifies their ideals after localization. The second
subscheme is presented by pullback along the ambient projection. -/
theorem regularSpecialization_puncturedIdeal {R A B C : Type}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (f : R →+* A) (a : B →+* C) (p : R →+* B) (hf : Function.Surjective f)
    (ha : Function.Surjective a) (t : B)
    (test : ∀ (D : Type) [CommRing D] (v : B →+* D), IsUnit (v t) →
      ((∃ x : Spec (.of D) ⟶ Spec (.of C), x ≫ Spec.map (CommRingCat.ofHom a) =
        Spec.map (CommRingCat.ofHom v)) ↔
      ∃ y : Spec (.of D) ⟶ Spec (.of A), y ≫ Spec.map (CommRingCat.ofHom f) =
        Spec.map (CommRingCat.ofHom v) ≫ Spec.map (CommRingCat.ofHom p))) :
    let S := Localization.Away t
    (RingHom.ker a).map (algebraMap B S) =
      ((RingHom.ker f).map p).map (algebraMap B S) := by
  intro S
  have fac {P Q D : Type} [CommRing P] [CommRing Q] [CommRing D]
      (u : P →+* Q) (hu : Function.Surjective u) (v : P →+* D) :
      (∃ x : Spec (.of D) ⟶ Spec (.of Q), x ≫ Spec.map (CommRingCat.ofHom u) =
        Spec.map (CommRingCat.ofHom v)) ↔ RingHom.ker u ≤ RingHom.ker v := by
    constructor
    · rintro ⟨x, hx⟩
      rw [← Spec.map_preimage x, ← Spec.map_comp] at hx
      have he := Spec.map_injective hx
      intro r hr
      rw [RingHom.mem_ker]
      change (CommRingCat.ofHom v) r = _
      rw [← he, CommRingCat.comp_apply]
      exact (congrArg (Spec.preimage x).hom (RingHom.mem_ker.mp hr)).trans (map_zero _)
    · intro h
      let w := u.liftOfSurjective hu ⟨v, h⟩
      refine ⟨Spec.map (CommRingCat.ofHom w), ?_⟩
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (u.liftOfSurjective_comp hu ⟨v, h⟩))
  have iff (L : Ideal S) :
      (RingHom.ker a).map (algebraMap B S) ≤ L ↔
        ((RingHom.ker f).map p).map (algebraMap B S) ≤ L := by
    let v := (Ideal.Quotient.mk L).comp (algebraMap B S)
    have unit : IsUnit (v t) := (IsLocalization.Away.algebraMap_isUnit (S := S) t).map (Ideal.Quotient.mk L)
    have eq := test _ v unit
    rw [fac a ha, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fac f hf] at eq
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    rw [← Ideal.mk_ker (I := L)]
    exact eq
  exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

end HodgeAtoms.Stack
