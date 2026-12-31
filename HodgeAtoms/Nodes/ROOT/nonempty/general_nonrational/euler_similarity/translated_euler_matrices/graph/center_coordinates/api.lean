module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The restricted substitution annihilates every non-Hodge center parameter. -/
theorem IsHodgeRestrictedDecomposition.kill_center_of_not_mem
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
    (j : Fin m) (i : JZ) (hi : i ∉ SZ) : σ₀ (ςc j i) = 0 := by
  unfold IsHodgeRestrictedDecomposition at h
  exact h.2.2.2.2.2.2.1 j i hi

end HodgeAtoms
