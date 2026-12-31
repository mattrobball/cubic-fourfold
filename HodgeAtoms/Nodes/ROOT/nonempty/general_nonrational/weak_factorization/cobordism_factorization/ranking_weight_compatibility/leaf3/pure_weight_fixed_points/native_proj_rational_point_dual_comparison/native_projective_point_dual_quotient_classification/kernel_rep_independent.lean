module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The homogeneous kernel relation is independent of the chosen nonzero
representative of a point of the native projectivization of the dual. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification.kernel_rep_independent"]
theorem nativeProjective_kernel_rep_independent
    (K : Type u) [Field K]
    (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ ψ : Module.Dual K V) (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (hline : Projectivization.mk K φ hφ = Projectivization.mk K ψ hψ) :
    RingHom.ker (SymmetricAlgebra.lift
      (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
        (Polynomial.X : Polynomial K))).toRingHom =
    RingHom.ker (SymmetricAlgebra.lift
      (((Algebra.linearMap K (Polynomial K)).comp ψ).smulRight
        (Polynomial.X : Polynomial K))).toRingHom := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K φ ψ hφ hψ).mp hline
  have haK : ((a : K) • ψ) = φ := ha
  have haKinv : ((a⁻¹ : Kˣ) : K) • φ = ψ := by
    rw [← haK, smul_smul]
    simp
  have key : ∀ (θ χ : Module.Dual K V) (c : K), c • χ = θ →
      SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp θ).smulRight
          (Polynomial.X : Polynomial K)) =
      (Polynomial.aeval (Polynomial.C c * Polynomial.X)).comp
        (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp χ).smulRight
            (Polynomial.X : Polynomial K))) := by
    intro θ χ c hc
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun v => ?_
    have hv : θ v = c * χ v := by
      have h := DFunLike.congr_fun hc v
      simpa [LinearMap.smul_apply, smul_eq_mul] using h.symm
    simp [hv]
    ring
  have h1 := key φ ψ (a : K) haK
  have h2 := key ψ φ ((a⁻¹ : Kˣ) : K) haKinv
  ext x
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · intro hx
    have hx0 : (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
          (Polynomial.X : Polynomial K))) x = 0 := hx
    have h2x : (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp ψ).smulRight
          (Polynomial.X : Polynomial K))) x =
        (Polynomial.aeval (Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X))
          ((SymmetricAlgebra.lift
            (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
              (Polynomial.X : Polynomial K))) x) := by
      rw [h2]; rfl
    rw [h2x, hx0, map_zero]
  · intro hx
    have hx0 : (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp ψ).smulRight
          (Polynomial.X : Polynomial K))) x = 0 := hx
    have h1x : (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
          (Polynomial.X : Polynomial K))) x =
        (Polynomial.aeval (Polynomial.C (a : K) * Polynomial.X))
          ((SymmetricAlgebra.lift
            (((Algebra.linearMap K (Polynomial K)).comp ψ).smulRight
              (Polynomial.X : Polynomial K))) x) := by
      rw [h1]; rfl
    rw [h1x, hx0, map_zero]

end HodgeAtoms
