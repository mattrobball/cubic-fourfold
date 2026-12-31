module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms



end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings



/-- The constant-term map kills every ideal `J n` of the cone-bulk filtration: a generator
`(s ⊗ m) ⊗ b` has either `m` supported in weights `≥ n + 1` (so `m₀ = 0`, as `wt 0 = 0`) or
`b ∈ J_B n`, whose coefficient at the surviving monomial `1` vanishes. -/
theorem coneBulkConstantTerm_eq_zero_of_mem
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (n : ℕ)
    (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))
    (hx : x ∈ data.J n) : coneBulkConstantTerm R S M d x = 0 := by
  have hx' : x ∈ (data.J n).restrictScalars R := hx
  rw [data.J_eq n] at hx'
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun c _ _ h => by rw [map_smul, h, smul_zero]) hx'
  rintro _ ⟨s, m, b, rfl, hm | hb⟩
  · have hm0 : m.coeff 0 = 0 := by
      by_contra h
      have h' := AddMonoidAlgebra.mem_supported.mp hm
        (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr h))
      simp only [Set.mem_ofPred_eq, map_zero] at h'
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    rw [coneBulkConstantTerm_tmul, hm0, mul_zero, zero_smul]
  · have h0 := ((superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 n b).mp hb (0, ∅)
      ⟨fun a => ⟨fun _ => by simp, fun _ => by simp⟩, by simp⟩
    rw [coneBulkConstantTerm_tmul, h0, zero_mul, zero_smul]


end HodgeAtoms.BlowupCoefficientRings
