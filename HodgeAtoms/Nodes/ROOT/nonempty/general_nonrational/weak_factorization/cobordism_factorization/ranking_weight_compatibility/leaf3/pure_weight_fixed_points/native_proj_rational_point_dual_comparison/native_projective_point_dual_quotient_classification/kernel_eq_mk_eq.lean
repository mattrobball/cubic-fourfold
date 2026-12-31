module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Conversely, equality of the homogeneous kernels associated to two nonzero
functionals implies that they represent the same point of the native
projectivization of the dual: evaluating at `SymmetricAlgebra.ι K V v` and
cancelling `Polynomial.X` gives equality of the kernels of the functionals
on `V`, and two nonzero functionals with the same kernel are proportional. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification.kernel_eq_mk_eq"]
theorem nativeProjective_mk_eq_of_kernel_eq
    (K : Type u) [Field K]
    (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ ψ : Module.Dual K V) (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (hker : RingHom.ker (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
          (Polynomial.X : Polynomial K))).toRingHom =
      RingHom.ker (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp ψ).smulRight
          (Polynomial.X : Polynomial K))).toRingHom) :
    Projectivization.mk K φ hφ = Projectivization.mk K ψ hψ := by
  have hι : ∀ (θ : Module.Dual K V) (v : V),
      SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp θ).smulRight
            (Polynomial.X : Polynomial K)) (SymmetricAlgebra.ι K V v) =
        Polynomial.C (θ v) * Polynomial.X := by
    intro θ v
    simp [SymmetricAlgebra.lift_ι_apply]
  have hzero : ∀ v : V, φ v = 0 ↔ ψ v = 0 := by
    intro v
    have hmem : SymmetricAlgebra.ι K V v ∈
        RingHom.ker (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
            (Polynomial.X : Polynomial K))).toRingHom ↔
        SymmetricAlgebra.ι K V v ∈
        RingHom.ker (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp ψ).smulRight
            (Polynomial.X : Polynomial K))).toRingHom := by
      rw [hker]
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hι φ v, hι ψ v] at hmem
    constructor
    · intro hv
      have hprod : Polynomial.C (ψ v) * Polynomial.X = 0 :=
        hmem.mp (by rw [hv]; simp)
      have hcoeff := congrArg (fun p : Polynomial K => p.coeff 1) hprod
      simpa using hcoeff
    · intro hv
      have hprod : Polynomial.C (φ v) * Polynomial.X = 0 :=
        hmem.mpr (by rw [hv]; simp)
      have hcoeff := congrArg (fun p : Polynomial K => p.coeff 1) hprod
      simpa using hcoeff
  obtain ⟨u, hu⟩ : ∃ u : V, φ u ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hφ (LinearMap.ext h)
  have hψu : ψ u ≠ 0 := fun h => hu ((hzero u).mpr h)
  set a : K := φ u / ψ u with ha_def
  have ha : a ≠ 0 := div_ne_zero hu hψu
  have hprop : a • ψ = φ := by
    apply LinearMap.ext
    intro v
    have hψw : ψ (v - (ψ v / ψ u) • u) = 0 := by
      simp [map_sub, smul_eq_mul, div_mul_cancel₀ _ hψu]
    have hφw : φ (v - (ψ v / ψ u) • u) = 0 := (hzero _).mpr hψw
    have hφv : φ v = (ψ v / ψ u) * φ u := by
      have h := hφw
      simp only [map_sub, map_smul, smul_eq_mul] at h
      exact eq_of_sub_eq_zero h
    show (a • ψ) v = φ v
    rw [LinearMap.smul_apply, smul_eq_mul, hφv, ha_def]
    ring
  refine (Projectivization.mk_eq_mk_iff K φ ψ hφ hψ).mpr ⟨Units.mk0 a ha, ?_⟩
  simpa using hprop

end HodgeAtoms
