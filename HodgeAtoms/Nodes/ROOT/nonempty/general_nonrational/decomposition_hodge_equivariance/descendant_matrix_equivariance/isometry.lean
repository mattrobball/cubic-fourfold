module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

public section
namespace HodgeAtoms

theorem genusZeroFundamentalSolution_map_isometry {H D I : Type}
    [AddCommGroup H] [Module ℂ H] [Zero D] [LinearOrder I]
    (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H)
    (g : H ≃ₗ[ℂ] H) (hB : ∀ x y, B (g x) (g y) = B x y)
    (hc : ∀ d k w y, cor d k (w.map g) (g y) = cor d k w y)
    (b : I → H) (odd : I → Bool) (x : H) (o : Bool) (d : D) (m : I →₀ ℕ) (n : ℕ) :
    g (genusZeroFundamentalSolution B b odd cor x o d m n) =
      genusZeroFundamentalSolution B (g ∘ b) odd cor (g x) o d m n := by
  classical
  cases n with
  | zero =>
    rw [genusZeroFundamentalSolution_zero, genusZeroFundamentalSolution_zero]
    split <;> simp only [map_zero]
  | succ k =>
    rw [genusZeroFundamentalSolution_succ, genusZeroFundamentalSolution_succ]
    split
    · exact map_zero g
    rw [map_smul]
    apply congrArg (_ • ·)
    apply B.injective
    rw [B.apply_symm_apply]
    let f := (B.toLinearMap ∘ₗ g.toLinearMap ∘ₗ B.symm.toLinearMap).restrictScalars ℚ
    have hword (w : List I) :
        f (cor d k (x :: w.map b)) = cor d k (g x :: w.map (g ∘ b)) := by
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := g.surjective z
      change B (g (B.symm (cor d k (x :: w.map b)))) (g y) = _
      rw [hB, B.apply_symm_apply]
      simpa only [List.map_cons, List.map_map] using (hc d k (x :: w.map b) y).symm
    exact (descendantBulkCoefficient_map f odd m (fun w => cor d k (x :: w.map b))).trans
      (congrArg (descendantBulkCoefficient odd m) (funext hword))

end HodgeAtoms
