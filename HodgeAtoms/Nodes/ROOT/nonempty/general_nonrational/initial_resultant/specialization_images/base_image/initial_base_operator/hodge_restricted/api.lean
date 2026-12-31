module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The linear substitution by the diagonal matrix with entry `1` on `S` and `0` off `S` sends
the variables with label outside `S` to `0` and fixes every other variable. -/
theorem bulkLinearSubstitution_diagIndicator
    {T : Type} [AddCommMonoid T] [Module ℂ T]
    {L : ℕ} (b : {k : ℕ // 0 < k} → T) (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (hj : Function.Injective j) (S : Finset (Fin (L + 1)))
    [∀ k, Decidable (∃ α ∉ S, j α = k)] :
    bulkLinearSubstitution b j
        (Matrix.diagonal (fun α : Fin (L + 1) => if α ∈ S then (1 : ℂ) else 0)) =
      (fun k => if ∃ α ∉ S, j α = k then 0 else b k) := by
  funext k
  by_cases hk : ∃ β, j β = k
  · obtain ⟨β, rfl⟩ := hk
    rw [bulkLinearSubstitution_apply_of_mem b j _ hj β,
      Finset.sum_eq_single β
        (fun β' _ hne => by rw [Matrix.diagonal_apply_ne _ hne.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    by_cases hβ : β ∈ S
    · rw [ite_eq_left hβ, one_smul, ite_eq_right]
      rintro ⟨α, hα, heq⟩
      exact hα (hj heq ▸ hβ)
    · rw [ite_eq_right hβ, zero_smul, ite_eq_left ⟨β, hβ, rfl⟩]
  · rw [bulkLinearSubstitution_apply_of_not_mem b j _ k hk, ite_eq_right]
    rintro ⟨α, -, heq⟩
    exact hk ⟨α, heq⟩

/-- The bulk-free substitution carried by a Hodge-restricted decomposition. -/
theorem IsHodgeRestrictedDecomposition.bulkFree
    {T L V VX VZ : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    [CommRing L] [Algebra ℂ L]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {gradeL : ℤ → Submodule ℂ L} {degC : C →+ ℤ} {wt : C →+ ℝ}
    {data : ConeBulkCompletionData ℂ L gradeL C degC wt d}
    {e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    {c : Module.Basis J ℂ V} {cX : Module.Basis JX ℂ VX} {cZ : Module.Basis JZ ℂ VZ}
    {S : Finset J} {SX : Finset JX} {SZ : Finset JZ}
    {jb : J → {k : ℕ // 0 < k}} {σ₀ : T →ₐ[ℂ] T}
    {τc : JX → T} {ςc : Fin m → JZ → T}
    {Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)}
    (h : IsHodgeRestrictedDecomposition ops data e c cX cZ S SX SZ jb σ₀ τc ςc Ψ) :
    IsBulkFreeSubstitution ops σ₀ (fun k => if ∃ α ∉ S, jb α = k then 0 else b k) := by
  unfold IsHodgeRestrictedDecomposition at h
  exact h.2.2.2.2.1

/-- The coordinates outside the source Hodge subset are killed by the bulk-free
substitution of a Hodge-restricted decomposition. -/
theorem IsHodgeRestrictedDecomposition.kill_of_not_mem
    {T L V VX VZ : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    [CommRing L] [Algebra ℂ L]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {gradeL : ℤ → Submodule ℂ L} {degC : C →+ ℤ} {wt : C →+ ℝ}
    {data : ConeBulkCompletionData ℂ L gradeL C degC wt d}
    {e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {J JX JZ : Type} {m : ℕ}
    {c : Module.Basis J ℂ V} {cX : Module.Basis JX ℂ VX} {cZ : Module.Basis JZ ℂ VZ}
    {S : Finset J} {SX : Finset JX} {SZ : Finset JZ}
    {jb : J → {k : ℕ // 0 < k}} {σ₀ : T →ₐ[ℂ] T}
    {τc : JX → T} {ςc : Fin m → JZ → T}
    {Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)}
    (h : IsHodgeRestrictedDecomposition ops data e c cX cZ S SX SZ jb σ₀ τc ςc Ψ)
    (i : JX) (hi : i ∉ SX) : σ₀ (τc i) = 0 := by
  unfold IsHodgeRestrictedDecomposition at h
  exact h.2.2.2.2.2.1 i hi

end HodgeAtoms
