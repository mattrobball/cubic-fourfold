module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_structure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_limit

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- A lifted degree-preserving bulk substitution transported along the presentation
of an actual cone-bulk algebra preserves the joint grading and parity and is continuous
for the ideal filtration. -/
theorem bulkLinearLift_preserves_structure
    {S : Type} [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {φ : Bulk[d] →ₐ[ℂ] Bulk[d]}
    (hφ : ∀ k : Pos,
      φ (natBulkGenerator ℂ d k) =
        bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    {Lhom : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData}
    (hcanon : ∀ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] Bulk[d],
      Lhom (degreewiseCompletionCanonicalMap data.quotData p) =
        degreewiseCompletionCanonicalMap data.quotData
          (Algebra.TensorProduct.map
            (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p))
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ, ∀ x : degreewiseBulkCoordinateCompletion data.quotData,
      (∀ w : ℤ, (data.quotData.quotientTower w).limπ m
        (degreewiseCompletionComponent data.quotData x w) = 0) →
      ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent data.quotData (Lhom x) w) = 0)
    {A : Type} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
    (F : ℕ → Ideal A) (hs : IsActualConeBulkStructure data e grading 𝒜 F)
    (σ : A → A) (hσ : ∀ x, e (σ x) = Lhom (e x)) :
    (∀ w p x, x ∈ grading (w, p) → σ x ∈ grading (w, p)) ∧
    (∀ p x, x ∈ 𝒜 p → σ x ∈ 𝒜 p) ∧
    ∀ n, ∃ m, ∀ x ∈ F m, σ x ∈ F n := by
  obtain ⟨hg, hp, hf⟩ := (isActualConeBulkStructure_iff data e grading 𝒜 F).mp hs
  let parity (p : ZMod 2) := (coneBulkPureTensorSpan ℂ S M d ⊤
    ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p)).map
      (bulkSuperParityEquiv ℂ d).toLinearMap)).comap
    (TensorProduct.congr (LinearEquiv.refl ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M))
      (bulkSuperParityEquiv ℂ d)).toLinearMap
  have hgraded := bulkLinearRawMap_graded data (hj := hj) hM φ hφ
  have hpar := bulkLinearRawMap_parity_mem (S := S) (M := M) (hj := hj) hM φ hφ
  refine ⟨?_, ?_, ?_⟩
  · intro w p x hx
    obtain ⟨hz, hlim⟩ := (hg w p x).mp hx
    apply (hg w p (σ x)).mpr
    rw [hσ]
    exact lift_preserves_degreeParity data (hj := hj) hM φ hφ parity hgraded hpar
      Lhom hcanon hcontrol (e x) w p hz hlim
  · intro p x hx
    apply (hp p (σ x)).mpr
    rw [hσ]
    exact degreewiseLimitIn_map_completion data Lhom
      (Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ)
      hcanon hcontrol (fun w _ hu => hgraded w hu) (parity p)
      (fun _ hu => hpar p hu) (e x) ((hp p x).mp hx)
  · intro n
    obtain ⟨m, hm⟩ := hcontrol n
    refine ⟨m, fun x hx => (hf n (σ x)).mpr ?_⟩
    rw [hσ]
    exact hm (e x) ((hf m x).mp hx)

end HodgeAtoms
