module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.api

/-!
The graded scalar extension of a pairing on sums of homogeneous classes with coefficients.
-/

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The graded extension of a pairing on two finite sums of homogeneous classes with
coefficients. -/
theorem gradedPairingExtension_sum
    {R : Type*} [CommRing R] {M : ℕ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {A : Type*} [Ring A] [Algebra R A]
    (P : LinearMap.BilinForm R (⨁ n, M n)) (ι σ : A →ₗ[R] A) {K : Type*} [Fintype K]
    (b : K → ⨁ n, M n) (deg : K → ℕ) (hb : ∀ i, ∃ α : M (deg i), b i = DirectSum.of M (deg i) α)
    (f g : K → A) :
    gradedPairingExtension P ι σ (∑ i, b i ⊗ₜ[R] f i) (∑ j, b j ⊗ₜ[R] g j) =
      ∑ i, ∑ j, P (b i) (b j) • (ι (f i) * (if Even (deg i) then g j else σ (g j))) := by
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨α, hα⟩ := hb i
  rw [hα]
  exact gradedPairingExtension_of_tmul P ι σ (deg i) α (f i) (b j) (g j)

end HodgeAtoms
