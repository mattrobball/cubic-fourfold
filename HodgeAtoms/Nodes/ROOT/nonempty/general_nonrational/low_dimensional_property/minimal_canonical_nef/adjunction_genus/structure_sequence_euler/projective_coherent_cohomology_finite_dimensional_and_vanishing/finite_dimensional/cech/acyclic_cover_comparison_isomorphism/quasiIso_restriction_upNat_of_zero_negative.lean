module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib

public section

open CategoryTheory Limits HomologicalComplex

namespace HodgeAtoms

/-- Restricting a quasi-isomorphism between complexes vanishing in negative degrees to `ℕ`
remains a quasi-isomorphism. -/
@[blueprint "quasiIso_restriction_upNat_of_zero_negative"]
theorem quasiIso_restriction_upNat_of_zero_negative
    {A : Type u} [Category.{v} A] [Abelian A]
    {K L : HomologicalComplex A (ComplexShape.up ℤ)}
    (φ : K ⟶ L)
    (hK : ∀ q : ℤ, q < 0 → IsZero (K.X q))
    (hL : ∀ q : ℤ, q < 0 → IsZero (L.X q))
    (hφ : QuasiIso φ) :
    QuasiIso (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat) := by
  have hKS : HomologicalComplex.IsStrictlySupported K ComplexShape.embeddingUpNat :=
    ⟨fun i' hi' => hK i' (by
      by_contra hge
      push_neg at hge
      exact hi' i'.toNat (Int.toNat_of_nonneg hge))⟩
  have hLS : HomologicalComplex.IsStrictlySupported L ComplexShape.embeddingUpNat :=
    ⟨fun i' hi' => hL i' (by
      by_contra hge
      push_neg at hge
      exact hi' i'.toNat (Int.toNat_of_nonneg hge))⟩
  haveI : IsIso (K.ιStupidTrunc ComplexShape.embeddingUpNat) := by
    rwa [HomologicalComplex.isIso_ιStupidTrunc_iff]
  haveI : IsIso (L.ιStupidTrunc ComplexShape.embeddingUpNat) := by
    rwa [HomologicalComplex.isIso_ιStupidTrunc_iff]
  have hQ : QuasiIso (HomologicalComplex.stupidTruncMap φ
      ComplexShape.embeddingUpNat) := by
    have h1 : QuasiIso (K.ιStupidTrunc ComplexShape.embeddingUpNat ≫ φ) := by
      apply quasiIso_comp _ _ <;> infer_instance
    rw [← HomologicalComplex.ιStupidTrunc_naturality] at h1
    exact (quasiIso_iff_comp_right _ _).1 h1
  have hQ' : QuasiIso (HomologicalComplex.extendMap
      (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat)
      ComplexShape.embeddingUpNat) := hQ
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).1 hQ'

end HodgeAtoms
