module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.isometry

public section
namespace HodgeAtoms

theorem ordinaryFourierSolutionRawTerm_map_isometry
    {H D I L J : Type} [Ring H] [Module ℂ H] [Zero D] [LinearOrder I]
    [AddCommMonoid L] [LinearOrder J] (degree : J → ℤ) (exponent : D → L)
    (character : D → ℂ) (b : Module.Basis I ℂ H) (deg : I → ℕ)
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (g : H ≃ₗ[ℂ] H) (hB : ∀ x y, B (g x) (g y) = B x y)
    (hc : ∀ d k w y, cor d k (w.map g) (g y) = cor d k w y)
    (τ : L → (J →₀ ℕ) → H) (v v' : L → (J →₀ ℕ) → Polynomial H)
    (hv : ∀ l m n, (v' l m).coeff n = g ((v l m).coeff n))
    (l : L) (m : J →₀ ℕ) (z : ℤ)
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    g (ordinaryFourierSolutionRawTerm degree exponent character (b.map g.symm) deg B cor τ v l m z t) =
      ordinaryFourierSolutionRawTerm degree exponent character b deg B cor
        (fun r s => g (τ r s)) v' l m z t := by
  classical
  have he : g ∘ ⇑(b.map g.symm) = ⇑b := by
    funext i
    simp only [Function.comp_apply, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [ordinaryFourierSolutionRawTerm_def, ordinaryFourierSolutionRawTerm_def]
  dsimp only
  split
  · exact map_zero g
  rw [map_smul, genusZeroFundamentalSolution_map_isometry B cor g hB hc, he]
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Module.Basis.map_apply, LinearEquiv.apply_symm_apply, hv]

end HodgeAtoms
