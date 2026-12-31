module

public import Mathlib.AlgebraicGeometry.Limits

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A morphism `r` from a scheme `Y` into a coproduct of schemes, whose pullback along every
coprojection except the `q`-th is empty, factors through the `q`-th coprojection. -/
theorem coproductFactor_of_isEmpty_pieces {I : Type u} [Small.{u} I] {M : I → Scheme.{u}}
    {Y : Scheme.{u}} (r : Y ⟶ (∐ M)) (q : I)
    (hempty : ∀ p : I, p ≠ q → IsEmpty ((pullback (Sigma.ι M p) r : Scheme))) :
    ∃ k : Y ⟶ M q, k ≫ Sigma.ι M q = r := by
  haveI : ∀ i : I, IsOpenImmersion (Sigma.ι M i) := fun i =>
    (sigmaOpenCover M).map_prop i
  have hrange : Set.range r ⊆ Set.range (Sigma.ι M q) := by
    rintro z ⟨y, rfl⟩
    obtain ⟨⟨p, x⟩, hx⟩ := (sigmaMk M).surjective (r y)
    rw [sigmaMk_mk] at hx
    by_cases hpq : p = q
    · subst hpq
      exact ⟨x, hx⟩
    · exfalso
      have hmem : r y ∈ (Sigma.ι M p).opensRange := by
        rw [← hx]
        exact SetLike.mem_coe.mp (by rw [Scheme.Hom.coe_opensRange]; exact ⟨x, rfl⟩)
      have hy : y ∈ Set.range (pullback.snd (Sigma.ι M p) r) := by
        rw [IsOpenImmersion.range_pullbackSnd]
        exact hmem
      obtain ⟨w, -⟩ := hy
      exact (hempty p hpq).false w
  exact ⟨IsOpenImmersion.lift (Sigma.ι M q) r hrange,
    IsOpenImmersion.lift_fac (Sigma.ι M q) r hrange⟩

end HodgeAtoms
