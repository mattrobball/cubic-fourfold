module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Module.Torsion.Int

public section

namespace HodgeAtoms

/-- A finitely generated abelian group element annihilated by every integer-valued linear
functional lies in the torsion submodule: its image in the torsion-free quotient, a finite free
abelian group, is separated by a coordinate functional unless it vanishes. Hence it has finite
additive order. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_algebraic"]
theorem masterNumericalPairingKernel_kernelTorsionAlgebraic {A : Type*} [AddCommGroup A]
    [Module ℤ A] [Module.Finite ℤ A] (x : A) (hx : ∀ φ : A →ₗ[ℤ] ℤ, φ x = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  have hmem : x ∈ Submodule.torsion ℤ A := by
    by_contra hne
    have hmk : (Submodule.Quotient.mk x : A ⧸ Submodule.torsion ℤ A) ≠ 0 := by
      rw [Ne, Submodule.Quotient.mk_eq_zero]
      exact hne
    letI : Module ℤ (A ⧸ Submodule.torsion ℤ A) := Submodule.Quotient.module _
    let b := Module.Free.chooseBasis ℤ (A ⧸ Submodule.torsion ℤ A)
    obtain ⟨i, hi⟩ : ∃ i, b.repr (Submodule.Quotient.mk x) i ≠ 0 := by
      by_contra h
      push Not at h
      apply hmk
      have hrepr : b.repr (Submodule.Quotient.mk x) = 0 := Finsupp.ext h
      have hinj := b.repr.injective (a₁ := Submodule.Quotient.mk x) (a₂ := 0) (by simpa using hrepr)
      exact hinj
    have h0 := hx ((b.coord i).comp (Submodule.mkQ (Submodule.torsion ℤ A)))
    rw [LinearMap.comp_apply, Submodule.mkQ_apply] at h0
    exact hi (by simpa [Module.Basis.coord_apply] using h0)
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hmem
  have ha0 : (a : ℤ) ≠ 0 := by
    have := a.2
    rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  have hax : @HSMul.hSMul ℤ A A
      (@instHSMul ℤ A (inferInstance : Module ℤ A).toDistribMulAction.toDistribSMul.toSMul)
      (a : ℤ) x = 0 := by
    rw [← @Submonoid.smul_def ℤ A _
      (inferInstance : Module ℤ A).toDistribMulAction.toDistribSMul.toSMul _ a x]
    exact ha
  refine ⟨a.1.natAbs, by simp [ha0], ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ a.1.natAbs x, Int.natCast_natAbs]
  rcases abs_choice (a : ℤ) with h | h
  · rw [h]; exact hax
  · rw [h]; simp [hax]

end HodgeAtoms
