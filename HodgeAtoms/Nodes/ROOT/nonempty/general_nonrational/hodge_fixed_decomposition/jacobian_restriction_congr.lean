module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs

public section

namespace HodgeAtoms

/-- A Jacobian-shaped map `v ↦ (∑_α g (DX i α) * v α, ∑_α g (DZ j l α) * v α)` built from a
function `g : A → L` stays bijective when `g` is replaced by a linear map `ρ` with the same
values; `ρ` then also has the values of every other function `r₀` equal to `g` at each point. -/
theorem exists_linearMap_jacobian_bijective {R A L : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [CommRing L] [Module R L]
    {JX JXt JZ : Type} [Fintype JXt] {m : ℕ}
    (ρ : A →ₗ[R] L) (g r₀ : A → L) (hg : ∀ x, ρ x = g x) (h₀ : ∀ x, r₀ x = g x)
    (DX : JX → JXt → A) (DZ : Fin m → JZ → JXt → A)
    (hbij : Function.Bijective (fun v : JXt → L =>
      ((fun i => ∑ α, g (DX i α) * v α, fun j l => ∑ α, g (DZ j l α) * v α) :
        (JX → L) × (Fin m → JZ → L)))) :
    ∃ ρ : A →ₗ[R] L, (∀ x, ρ x = r₀ x) ∧
      Function.Bijective (fun v : JXt → L =>
        ((fun i => ∑ α, ρ (DX i α) * v α, fun j l => ∑ α, ρ (DZ j l α) * v α) :
          (JX → L) × (Fin m → JZ → L))) :=
  ⟨ρ, fun x => (hg x).trans (h₀ x).symm, by simpa only [hg] using hbij⟩

end HodgeAtoms
