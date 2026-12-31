module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.column_values

public section

namespace HodgeAtoms

/-- The scalar row of a restricted vector-valued column is represented by applying
its coordinate functional before restriction, with the row sign on the result. -/
theorem kirwanRow_represents
    {K J M B Λ : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommMonoid Λ] [AddCommGroup M] [Module ℂ M]
    (D : AddSubmonoid Λ) (p : K → ZMod 2) (coords : K → J →₀ ℂ)
    (exponent : B → J →₀ ℕ) (sign : B → ℤ)
    (row : ℕ) (i : K) (hrow : (row : ZMod 2) = p i)
    (L : ℕ → M →ₗ[ℂ] ℂ)
    {C : D → (J →₀ ℕ) → ℤ → M} {A : D → (K →₀ ℕ) → ℤ → M}
    {cf : D → B → ℕ → ℤ → ℂ} {F : D → (K →₀ ℕ) → ℤ → ℤ → ℂ}
    (hr : ∀ β n k, A β n k = finiteSliceRestrictionCoefficient p coords (fun m => C β m k) n)
    (hc : ∀ β ν z k, cf β ν z k = sign ν • L z (C β (exponent ν) k))
    (hf : ∀ β n k z, F β n k z =
      if 0 ≤ z then (-1 : ℂ) ^ (TauCeti.oddDegree p n * row) * L z.toNat (A β n k) else 0) :
    ∃ (r : ℕ) (c : D → (J →₀ ℕ) → ℤ → ℕ → ℂ), (r : ZMod 2) = p i ∧
      (∀ β β₁ : D, β₁.val = β.val → ∀ ν z k, cf β₁ ν z k = sign ν • c β (exponent ν) k z) ∧
      ∀ β n k z, F β n k z =
        if 0 ≤ z then (-1 : ℂ) ^ (TauCeti.oddDegree p n * r) *
          finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0 := by
  refine ⟨row, fun β m k z => L z (C β m k), hrow, ?_, ?_⟩
  · intro β β₁ he ν z k
    exact (congrArg (fun b => cf b ν z k) (Subtype.ext he : β₁ = β)).trans (hc β ν z k)
  · intro β n k z
    refine (hf β n k z).trans (if_congr Iff.rfl ?_ rfl)
    refine congrArg (fun x : ℂ => (-1 : ℂ) ^ (TauCeti.oddDegree p n * row) * x) ?_
    exact (congrArg (L z.toNat) (hr β n k)).trans
      (kirwanColumn_restriction_values p coords (fun m => C β m k) n (L z.toNat))

end HodgeAtoms
