module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Finite-cover equalizer criterion: the equalizer of two sections of a finite
morphism, composed with a finite morphism, has closed range. -/
@[blueprint "finite_equalizer_range_closed"]
theorem finiteEqualizer_range_isClosed {PV ZV U0 : Scheme.{u}}
    (pV : PV ⟶ ZV) (hpV : IsFinite pV) (φ : U0 ⟶ PV) (hφ : IsFinite φ)
    (g₁ g₂ : PV ⟶ U0) (hg₁ : g₁ ≫ φ = 𝟙 PV) (hg₂ : g₂ ≫ φ = 𝟙 PV) :
    IsClosed (Set.range ⇑(Limits.equalizer.ι g₁ g₂ ≫ pV)) := by
  haveI : IsFinite pV := hpV
  haveI : IsFinite φ := hφ
  haveI : IsSeparated φ := by infer_instance
  have hι : IsClosedImmersion (Limits.equalizer.ι g₁ g₂) :=
    isClosedImmersion_equalizer_ι φ (by rw [hg₁, hg₂])
  haveI : IsClosedImmersion (Limits.equalizer.ι g₁ g₂) := hι
  have hclosedmap : IsClosedMap ⇑pV := by
    haveI : IsProper pV := by infer_instance
    haveI : UniversallyClosed pV := by infer_instance
    exact pV.isClosedMap
  have hrange : Set.range ⇑(Limits.equalizer.ι g₁ g₂ ≫ pV) =
      ⇑pV '' Set.range ⇑(Limits.equalizer.ι g₁ g₂) := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⇑(Limits.equalizer.ι g₁ g₂) x, ⟨x, rfl⟩, by simpa using hx⟩
    · rintro ⟨z, ⟨x, hx⟩, hz⟩
      exact ⟨x, by simpa [hx] using hz⟩
  rw [hrange]
  exact hclosedmap _ (Limits.equalizer.ι g₁ g₂).isClosedEmbedding.isClosed_range

end HodgeAtoms.Stack
