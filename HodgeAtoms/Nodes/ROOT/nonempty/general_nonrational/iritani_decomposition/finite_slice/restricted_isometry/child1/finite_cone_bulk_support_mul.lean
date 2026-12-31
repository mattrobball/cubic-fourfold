module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_support_approx
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_product_approx
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_raw_support_mul

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- Finite coordinate support is closed under multiplication. -/
@[blueprint "finite_cone_bulk_support_mul"]
theorem finiteConeBulkSupportMul
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (coords : Finset {a : ℕ // 0 < a})
    (x y : coneBulkCompletedAlgebra data)
    (hx : x ∈ finiteConeBulkCompletion data coords)
    (hy : y ∈ finiteConeBulkCompletion data coords) :
    x * y ∈ finiteConeBulkCompletion data coords := by
  classical
  let P := (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
    (MvPolynomial {a // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a // Odd (d a)} →₀ R))
  let Bad : (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)}) → Prop :=
    fun ν => (∃ a ∈ ν.1.support, a.val ∉ coords) ∨ (∃ a ∈ ν.2, a.val ∉ coords)
  apply (mem_finiteConeBulkCompletion data coords (x * y)).2
  intro β ν hν
  let N := coneBulkCoefficientLevel wt β ν
  obtain ⟨p, hp, hpx⟩ := finiteConeBulkSupportApprox data coords x hx N
  obtain ⟨q, hq, hqy⟩ := finiteConeBulkSupportApprox data coords y hy N
  have h := finiteConeBulkProductApprox data x y p q N hpx hqy β ν (le_rfl)
  rw [← h]
  exact finiteConeBulkRawSupportMul coords p q hp hq β ν hν

end HodgeAtoms.BlowupCoefficientRings
