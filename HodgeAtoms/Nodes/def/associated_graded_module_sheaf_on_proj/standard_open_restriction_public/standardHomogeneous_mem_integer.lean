module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry HomogeneousLocalization

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

@[blueprint "def.associated_graded_module_sheaf_on_proj.standard_open_restriction.standard_homogeneous_mem_integer"]
theorem standardHomogeneous_mem_integer (n : ℕ) (g : R)
    (hg : g ∈ 𝒜 n) : g ∈ 𝒜ℤ (n : ℤ) := by
  change (∀ ⦃d⦄, g.coeff d ≠ 0 → Finsupp.weight (1 : Fin 6 → ℕ) d = n) at hg
  change ∀ ⦃d⦄, g.coeff d ≠ 0 →
    Finsupp.weight (1 : Fin 6 → ℤ) d = (n : ℤ)
  intro d hd
  have h := hg hd
  rw [Finsupp.weight_apply] at h ⊢
  simp only [Pi.one_apply, nsmul_one] at h ⊢
  exact_mod_cast h


end HodgeAtoms
