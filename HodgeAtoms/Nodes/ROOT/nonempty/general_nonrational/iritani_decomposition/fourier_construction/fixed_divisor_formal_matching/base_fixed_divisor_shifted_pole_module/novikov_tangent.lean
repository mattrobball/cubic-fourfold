module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.novikov_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.novikov_operator

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution

public section

open Classical

namespace HodgeAtoms

/-- Replace a tangent equation on basis columns by the Novikov recursion on all inputs. -/
theorem novikov_operator_of_tangent_equation
    {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (b : Module.Basis I A H) (bo : I → Bool)
    (ha : ∀ d k x y xs, cor d k ((x + y) :: xs) = cor d k (x :: xs) + cor d k (y :: xs))
    (hs : ∀ d k (p : A) x xs, cor d k ((p • x) :: xs) = p • cor d k (x :: xs))
    (L : H →ₗ[A] H) (c : D → A) (hc : c 0 = 0)
    (hq : ∀ j, ∃ p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A),
      (∀ d, ∀ t ∈ (p d 0).support, t.2 = 0) ∧
      ∀ d r, c d • genusZeroFundamentalSolution pairing bulk odd cor (b j) (bo j) d 0 (r+1) =
        fundamentalSolutionTangentCoefficient pairing bulk odd cor b bo p d 0 (-(r : ℤ)) -
          L (genusZeroFundamentalSolution pairing bulk odd cor (b j) (bo j) d 0 r)) :
    let M := fun d r y => genusZeroFundamentalSolution pairing bulk odd cor y false d 0 r
    ∀ d r y, c d • M d (r+1) y + L (M d r y) - M d r (L y) =
      ∑ e ∈ (Finset.antidiagonal d).filter (fun e => e.2 ≠ 0),
        c e.2 • M e.1 r (M e.2 1 y) := by
  classical
  let M (d : D) (r : ℕ) : H →ₗ[A] H := {
    toFun := fun y => genusZeroFundamentalSolution pairing bulk odd cor y false d 0 r
    map_add' := fun x y => genusZeroFundamentalSolution_add pairing bulk odd cor ha x y false d 0 r
    map_smul' := fun p x => genusZeroFundamentalSolution_smul pairing bulk odd cor hs p x false d 0 r
  }
  have hM (d : D) (r : ℕ) (j : I) :
      genusZeroFundamentalSolution pairing bulk odd cor (b j) (bo j) d 0 r = M d r (b j) := by
    change _ = genusZeroFundamentalSolution pairing bulk odd cor (b j) false d 0 r
    cases r with
    | zero => simp only [genusZeroFundamentalSolution_zero]
    | succ r => simp [genusZeroFundamentalSolution_succ]
  have h0 (d : D) (y : H) : M d 0 y = if d = 0 then y else 0 := by
    change genusZeroFundamentalSolution pairing bulk odd cor y false d 0 0 = _
    simp [genusZeroFundamentalSolution_zero]
  refine novikov_operator_of_basis_convolution b M L c hc h0 ?_
  intro j
  obtain ⟨p, hp, he⟩ := hq j
  refine ⟨fun d => (p d 0).sum fun t a => a • b t.1, ?_⟩
  intro d r
  have h := he d r
  rw [hM, hM, fundamentalSolutionTangentCoefficient_empty_bulk_convolution
    pairing bulk odd cor b bo M hM p hp] at h
  exact h

end HodgeAtoms
