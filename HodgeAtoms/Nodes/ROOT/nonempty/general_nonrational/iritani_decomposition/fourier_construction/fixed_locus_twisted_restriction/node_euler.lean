module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_moments
import Mathlib.Algebra.Group.Commute.Units

public section
namespace HodgeAtoms

/-- Expand only the occupied flags. The Euler caps E need not commute with one
another or with the cotangent caps at other flags. -/
theorem bigJFixed_node_euler {R : Type*} [Ring R] {n : ℕ}
    (E ψ : Fin n → R) (u : Fin n → Rˣ) (m : Fin n → ℕ)
    (hn : ∀ i, ψ i ^ m i = 0) (hc : ∀ i, Commute (ψ i) (u i : R)) :
    ∃ d : Fin n → Rˣ, (∀ i, (d i : R) = -ψ i - (u i : R)) ∧
      (List.ofFn fun i => E i * (↑((d i)⁻¹) : R)).prod =
        (List.ofFn fun i => E i *
          (-(∑ j ∈ Finset.range (m i), (-ψ i) ^ j * (↑(u i ^ (-(j : ℤ) - 1)) : R)))).prod := by
  let v (i : Fin n) := -(∑ j ∈ Finset.range (m i),
    (-ψ i) ^ j * (↑(u i ^ (-(j : ℤ) - 1)) : R))
  have hv (i : Fin n) : v i * (-ψ i - (u i : R)) = 1 :=
    bigJFixed_smoothing (u i) (ψ i) (m i) (hn i) (hc i)
  have hv' (i : Fin n) : (-ψ i - (u i : R)) * v i = 1 := by
    have h : Commute (-ψ i - (u i : R)) (v i) := by
      apply Commute.neg_right
      apply Commute.sum_right
      intro j _
      exact (((Commute.refl (-ψ i)).sub_left (hc i).neg_left.symm).pow_right j).mul_right
        (((hc i).neg_left.sub_left (Commute.refl _)).units_zpow_right _)
    exact h.eq.trans (hv i)
  exact ⟨fun i => ⟨_, _, hv' i, hv i⟩, fun _ => rfl, rfl⟩

end HodgeAtoms
