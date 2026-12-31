module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import Mathlib.Algebra.Algebra.Equiv

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- Transport an actual cone-bulk structure across an algebra isomorphism: pulling the bidegree,
parity and filtration submodules back along the inverse of the isomorphism gives an actual
cone-bulk structure for the identity identification with the completed algebra. -/
theorem isActualConeBulkStructure_of_equiv
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule R A) (𝒜 : ZMod 2 → Submodule R A) (F : ℕ → Ideal A)
    (hG : IsActualConeBulkStructure data e grading 𝒜 F) :
    IsActualConeBulkStructure data
      (AlgEquiv.refl : coneBulkCompletedAlgebra data ≃ₐ[R] coneBulkCompletedAlgebra data)
      (fun wp => Submodule.comap e.symm.toLinearMap (grading wp))
      (fun p => Submodule.comap e.symm.toLinearMap (𝒜 p))
      (fun m => Ideal.comap e.symm.toRingHom (F m)) := by
  unfold IsActualConeBulkStructure at hG ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro w p x
    change e.symm x ∈ grading (w, p) ↔ _
    rw [hG.1 w p (e.symm x)]
    simp [e.apply_symm_apply]
  · intro p x
    change e.symm x ∈ 𝒜 p ↔ _
    rw [hG.2.1 p (e.symm x)]
    simp [e.apply_symm_apply]
  · intro n x
    change e.symm x ∈ F n ↔ _
    rw [hG.2.2 n (e.symm x)]
    simp [e.apply_symm_apply]

end HodgeAtoms.BlowupCoefficientRings
