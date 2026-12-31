module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public noncomputable section

namespace HodgeAtoms

universe w₁ w₂ w₃ w₄

/-- Flatness transports across a commuting square of ring isomorphisms: if the isos
`e₁ : R ≅+* R'` and `e₂ : S ≅+* S'` intertwine `φ : R →+* S` and `ψ : R' →+*
S'` and `ψ` is flat, then `φ` is flat. -/
@[blueprint "ringHomFlat_of_iso_commSquare"]
theorem ringHomFlat_of_iso_commSquare {R S R' S' : Type*} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S']
    (φ : R →+* S) (ψ : R' →+* S') (e₁ : R ≃+* R') (e₂ : S ≃+* S')
    (hsq : ψ.comp e₁.toRingHom = e₂.toRingHom.comp φ) (hψ : RingHom.Flat ψ) :
    RingHom.Flat φ := by
  have h1 : RingHom.Flat (ψ.comp e₁.toRingHom) :=
    (RingHom.Flat.comp_iff_of_bijective_right e₁.bijective).mpr hψ
  rw [hsq] at h1
  exact (RingHom.Flat.comp_iff_of_bijective_left e₂.bijective).mp h1

end HodgeAtoms
