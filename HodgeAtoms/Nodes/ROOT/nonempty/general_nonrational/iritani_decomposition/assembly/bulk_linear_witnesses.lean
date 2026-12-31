module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_transport.api
public import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct
open HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open LinearMap (BilinForm)

open HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
namespace HodgeAtoms

theorem transportFilteredSubstitutionWitnesses
    {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    (grading : ℤ × ZMod 2 → Submodule ℂ A)
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A)
    [GradedAlgebra 𝒜]
    (F : ℕ → Ideal A)
    (φ : Module.Basis L ℂ V)
    (l₀ : L)
    (deg : L → ℤ)
    (B : BilinForm ℂ V)
    (d_dual : L → V)
    (pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ)
    (c_Y : M_Y → A)
    (a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ)
    (θ : A ≃ₐ[ℂ] A)
    (hg : ∀ w p x, x ∈ grading (w, p) → θ x ∈ grading (w, p))
    (hp : ∀ p x, x ∈ 𝒜 p → θ x ∈ 𝒜 p)
    (hi : ∀ p x, x ∈ 𝒜 p → θ.symm x ∈ 𝒜 p)
    (hf : ∀ n, ∃ m, ∀ x ∈ F m, θ x ∈ F n)
    (hc : ∀ d, θ (c_Y d) = c_Y d)
    (P : (L → A) → Prop)
    (hP : ∀ u, P u → P (θ ∘ u))
    (u : L → A)
    (star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)) :
    let W := fun (b : L → A) (s : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)) =>
      ∃ (pieces : ZMod 2 → Submodule ℂ V) (dec : DirectSum.Decomposition pieces)
        (BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A)
        (h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ)
        (v : {l : L // l ≠ l₀ ∧ deg l = 2} → A)
        (u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A)
        (exp_v : M_Y → A)
        (c_eval : L → L → L → A),
        letI := dec
        P b ∧ filteredActualQuantumCoefficientSubstitution grading 𝒜 pieces F φ l₀ deg B
          d_dual BA pair c_Y a b h v u' exp_v c_eval s
    let E := θ.toLinearEquiv.rTensor V
    let inv := E.symm.toLinearMap.toAddMonoidHom
    W u star → W (θ ∘ u) (((star.comp inv).compl₂ inv).compr₂ E.toLinearMap.toAddMonoidHom) := by
  intro W E inv hW
  obtain ⟨pieces, dec, BA, h, v, u', expv, ce, hP₀, hs⟩ := hW
  let _ := dec
  exact ⟨pieces, dec, ((BA.comp inv).compl₂ inv).compr₂ θ.toLinearMap.toAddMonoidHom,
    h, θ ∘ v, θ ∘ u', θ ∘ expv, (fun i j k => θ (ce i j k)), hP u hP₀,
    filteredActualQuantumCoefficientSubstitution_transport grading 𝒜 pieces F φ l₀ deg B
      d_dual BA pair c_Y a u h v u' expv ce star θ hg hp hi hf hc hs⟩

end HodgeAtoms
