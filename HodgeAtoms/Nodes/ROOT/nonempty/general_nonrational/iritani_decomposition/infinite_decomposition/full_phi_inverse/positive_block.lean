module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.positive_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration.api
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology

public section

open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

local notation "BulkIndex[" d "]" =>
  ((({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
    Finset {a : {n : ℕ // 0 < n} // Odd (d a)}))

open BlowupCoefficientRings
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

/-- Bundled completeness, two-sidedness, closedness, cofinality and kernel facts for the
positive cone-bulk filtration. -/
theorem positive_block
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (hwt : wt = (Nat.castAddMonoidHom ℝ).comp energy)
    (coeff₀ : ℕ → ℤ → S →ₗ[ℂ] ℂ) (du : ℤ)
    (degB : BulkIndex[d] → ℤ) (parB : BulkIndex[d] → ZMod 2)
    (hdegB : ∀ mb : BulkIndex[d],
      degB mb = (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
    (coeff_sep : ∀ s : S, (∀ j k, coeff₀ j k s = 0) → s = 0)
    (coeff_degree : ∀ {w : ℤ} {s : S}, s ∈ GS w → ∀ j k,
      coeff₀ j k s ≠ 0 → 2 * (j : ℤ) + k * du = w)
    (grading : ℤ × ZMod 2 → Submodule ℤ (degreewiseBulkCoordinateCompletion data.quotData))
    [GradedRing grading]
    (grading_iff : ∀ w x, x ∈ grading w ↔
      ∀ c mb j k, coeff₀ j k (coneBulkCoefficient data c mb x) ≠ 0 →
        degM c + degB mb + 2 * (j : ℤ) + k * du = w.1 ∧ parB mb = w.2)
    (π : degreewiseBulkCoordinateCompletion data.quotData →+* S)
    (hπ : ∀ x, π x = coneBulkCoefficient data 0 (0, ∅) x)
    (hpos : ∀ c : M, c ≠ 0 → 0 < energy c)
    (bulkOrderF : BulkIndex[d] → ℕ)
    (hbulk : ∀ mb, bulkOrderF mb = coneBulkOrder mb)
    (coeffF : M → BulkIndex[d] → degreewiseBulkCoordinateCompletion data.quotData → S)
    (hcoeff : ∀ c mb x, coeffF c mb x = coneBulkCoefficient data c mb x)
    (I : ℕ → Ideal (degreewiseBulkCoordinateCompletion data.quotData))
    (hI : ∀ p x, x ∈ I p ↔
      ∀ c mb, energy c + bulkOrderF mb < p → coeffF c mb x = 0) :
    completeSeparatedFilteredGradedRing
        (degreewiseBulkCoordinateCompletion data.quotData) grading I ∧
      (∀ p, (I p).IsTwoSided) ∧
      (∀ p, @IsClosed _ (degreewiseCompletionTopology data.quotData)
        (I p : Set (degreewiseBulkCoordinateCompletion data.quotData))) ∧
      (∀ n : ℕ, ∃ p : ℕ, ∀ x,
        x ∈ I p → x ∈ coneBulkNativeLevel data n) ∧
      (∀ p : ℕ, ∃ n : ℕ, ∀ x,
        x ∈ coneBulkNativeLevel data n → x ∈ I p) ∧
      RingHom.ker π = I 1 := by
  have hIpos : ∀ p x, x ∈ I p ↔
      x ∈ coneBulkPositiveSet data energy p := by
    intro p x
    rw [hI p x, mem_coneBulkPositiveSet_iff]
    constructor
    · intro h c mb hlt
      rw [← hcoeff c mb x]
      exact h c mb (by rw [hbulk mb]; exact hlt)
    · intro h c mb hlt
      rw [hcoeff c mb x]
      exact h c mb (by rw [hbulk mb] at hlt; exact hlt)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact completeSeparatedFilteredGradedRing_of_coeff_criterion data energy hwt
      coeff₀ du degB parB hdegB coeff_sep coeff_degree grading grading_iff I hIpos
  · exact isTwoSided_positiveSet data energy I hIpos
  · intro p
    have hset : (I p : Set (degreewiseBulkCoordinateCompletion data.quotData)) =
        coneBulkPositiveSet data energy p := Set.ext (hIpos p)
    rw [hset]
    exact isClosed_coneBulkPositiveSet data energy p
  · intro n
    obtain ⟨p, hp⟩ := coneBulkPositiveSet_subset_nativeLevel data energy hwt n
    exact ⟨p, fun x hx => hp x ((hIpos p x).mp hx)⟩
  · intro p
    obtain ⟨n, hn⟩ := coneBulkNativeLevel_subset_positiveSet data energy hwt p
    exact ⟨n, fun x hx => (hIpos p x).mpr (hn x hx)⟩
  · exact ker_eq_positiveSet_one data energy hpos π hπ (I 1) (hIpos 1)

end HodgeAtoms
