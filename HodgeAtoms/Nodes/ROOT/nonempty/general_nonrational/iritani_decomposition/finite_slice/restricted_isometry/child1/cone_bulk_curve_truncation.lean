module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import TauCeti.Algebra.MonoidAlgebra.Supported

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped TensorProduct DirectSum Classical

/-- A curve monomial at or above the cutoff vanishes in the finite truncation. -/
@[blueprint "cone_bulk_curve_truncation"]
theorem coneBulkCurveTruncation
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (n : ℕ) (β : M)
    (hβ : ((n + 1 : ℕ) : ℝ) ≤ wt β) :
    ConeBulkTruncationZero data n (degreewiseCompletionCanonicalMap data.quotData
      (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single β (1 : R)) ⊗ₜ[R] 1)) := by
  let B := MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
    ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)
  let p := (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single β (1 : R)) ⊗ₜ[R] (1 : B))
  have hp : p ∈ data.J n := by
    change p ∈ (data.J n).restrictScalars R
    rw [data.J_eq n]
    apply Submodule.subset_span
    exact ⟨1, AddMonoidAlgebra.single β 1, 1, rfl,
      Or.inl (AddMonoidAlgebra.single_mem_supported (1 : R) hβ)⟩
  letI : Ring ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] B) := Algebra.TensorProduct.instRing
  letI : ∀ w : ℤ, AddCommGroup ↥((data.quotData.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.Decomposition data.grading := data.quotData.internal.chooseDecomposition
  obtain ⟨st, _, hactual, _⟩ := actualConeBulkSuperGrading_exists data
    (AlgEquiv.refl : coneBulkCompletedAlgebra data ≃ₐ[R] coneBulkCompletedAlgebra data)
  have hfil (x : coneBulkCompletedAlgebra data) :
      x ∈ st.2.2.2.2.2 n ↔ ConeBulkTruncationZero data n x := by
    have h := isActualConeBulkStructure_filtration_iff data
      (AlgEquiv.refl : coneBulkCompletedAlgebra data ≃ₐ[R] coneBulkCompletedAlgebra data)
      st.1 st.2.2.2.1 st.2.2.2.2.2 hactual n x
    simp only [AlgEquiv.coe_refl, id_eq] at h
    exact ⟨fun hx => coneBulkTruncationZero_of_components data n x (h.mp hx),
      fun hx => h.mpr (coneBulkTruncationZero_component data n x hx)⟩
  have hcanon : ∀ q ∈ data.J n,
      ConeBulkTruncationZero data n (degreewiseCompletionCanonicalMap data.quotData q) := by
    intro q hq
    apply (hfil _).mp
    rw [← DirectSum.sum_support_decompose data.grading q, map_sum]
    apply (st.2.2.2.2.2 n).sum_mem
    intro w hw
    apply (hfil _).mpr
    apply coneBulkTruncationZero_of_components
    intro v
    let K (j : ℕ) : Submodule R (data.grading w) :=
      ((data.J j).restrictScalars R).comap (data.grading w).subtype
    let z : (data.quotData.quotientTower w).lim :=
      TauCeti.ModuleTower.toLimQuotients K
        (data.quotData.kernel_antitone w) (DirectSum.decompose data.grading q w)
    have heq : degreewiseCompletionCanonicalMap data.quotData
        ((DirectSum.decompose data.grading q w : data.grading w) : _) =
        DirectSum.of (fun i => ↥((data.quotData.quotientTower i).lim)) w z := by
      exact degreewiseCompletionCanonicalMap_of_mem data.quotData w _
    rw [heq]
    have hc : degreewiseCompletionComponent data.quotData
        (DirectSum.of (fun i => ↥((data.quotData.quotientTower i).lim)) w z) v =
        (DirectSum.of (fun i => ↥((data.quotData.quotientTower i).lim)) w z) v :=
      degreewiseCompletionComponent_eq_apply data.quotData _ v
    rw [hc]
    by_cases hv : v = w
    · subst v
      rw [DirectSum.of_eq_same]
      rw [TauCeti.ModuleTower.limπ_apply (data.quotData.quotientTower w) n z]
      dsimp only [z]
      rw [TauCeti.ModuleTower.coe_toLimQuotients_apply]
      apply (TauCeti.ModuleTower.quotientsπ_eq_zero_iff _ _).2
      apply (data.quotData.kernel_iff w n _).2
      exact (data.quotData.homogeneous n) w hq
    · rw [DirectSum.of_eq_of_ne _ _ _ hv, map_zero]
  exact hcanon p hp

end HodgeAtoms
