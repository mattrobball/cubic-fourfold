module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div

public section

open Polynomial

/-- Reflection of the three divisibilities of condition (★) along an injective ring
homomorphism `ψ : R →+* R'`: for monic `f, g ∈ R[X]` with `m = natDegree g`, if `ψ(g)` divides
`ψ(f) ^ m'`, `(ψ(f))' ^ m'` and `(ψ(f))'' ^ m'` in `R'[X]`, where `m' = natDegree ψ(g)`, then `g`
divides `f ^ m`, `(f') ^ m` and `(f'') ^ m` in `R[X]`. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom_injective"]
theorem HodgeAtoms.star_dvd_of_map_of_injective {R R' : Type*} [CommRing R] [CommRing R']
    (ψ : R →+* R') (hψ : Function.Injective ψ) {f g : R[X]} (_hf : f.Monic) (hg : g.Monic)
    (h₀ : g.map ψ ∣ f.map ψ ^ (g.map ψ).natDegree)
    (h₁ : g.map ψ ∣ derivative (f.map ψ) ^ (g.map ψ).natDegree)
    (h₂ : g.map ψ ∣ derivative (derivative (f.map ψ)) ^ (g.map ψ).natDegree) :
    g ∣ f ^ g.natDegree ∧ g ∣ derivative f ^ g.natDegree ∧
      g ∣ derivative (derivative f) ^ g.natDegree := by
  rw [natDegree_map_eq_of_injective hψ] at h₀ h₁ h₂
  simp only [derivative_map, ← Polynomial.map_pow, map_dvd_map ψ hψ hg] at h₀ h₁ h₂
  exact ⟨h₀, h₁, h₂⟩
