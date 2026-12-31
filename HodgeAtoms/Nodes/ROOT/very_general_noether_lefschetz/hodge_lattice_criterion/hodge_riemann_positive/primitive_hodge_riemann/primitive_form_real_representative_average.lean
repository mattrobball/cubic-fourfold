module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public section

/-- Averaging two elements of a complex vector space preserves their common subspaces and linear
class. A family of linear evaluations also shows the average is real when the inputs are conjugates. -/
@[blueprint "primitive_form_real_representative_average"]
theorem primitive_form_real_representative_average
    {Y : Type} {U : Y → Type*}
    {A TSpace HSpace : Type}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup TSpace] [Module ℂ TSpace]
    [AddCommGroup HSpace] [Module ℂ HSpace]
    (φ ψ : A) (toT : A →ₗ[ℂ] TSpace) (toH : A →ₗ[ℂ] HSpace)
    (T : Submodule ℂ TSpace) (H : Submodule ℂ HSpace)
    (eval : ∀ (y : Y) (u : U y), A →ₗ[ℂ] ℂ)
    (hψconj : ∀ (y : Y) (u : U y),
      eval y u ψ = starRingEnd ℂ (eval y u φ))
    (hφT : toT φ ∈ T) (hψT : toT ψ ∈ T)
    (hφH : toH φ ∈ H) (hψH : toH ψ ∈ H)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (cl : A →ₗ[ℂ] V) (b : V)
    (hφclass : cl φ = b) (hψclass : cl ψ = b) :
    let α' : A := midpoint ℂ φ ψ;
    toT α' ∈ T ∧
    (∀ (y : Y) (u : U y), (eval y u α').im = 0) ∧
    toH α' ∈ H ∧
    cl α' = b := by
  show toT (midpoint ℂ φ ψ) ∈ T ∧
    (∀ (y : Y) (u : U y), (eval y u (midpoint ℂ φ ψ)).im = 0) ∧
    toH (midpoint ℂ φ ψ) ∈ H ∧
    cl (midpoint ℂ φ ψ) = b
  rw [midpoint_eq_smul_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_add]
    exact T.smul_mem _ (T.add_mem hφT hψT)
  · intro y u
    rw [map_smul, map_add, hψconj y u]
    simp [smul_eq_mul]
  · rw [map_smul, map_add]
    exact H.smul_mem _ (H.add_mem hφH hψH)
  · rw [map_smul, map_add, hφclass, hψclass, smul_add, ← add_smul]
    norm_num
