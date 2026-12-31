module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Analytification.PresentationFlatness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Oka.Polynomial
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.MvPolynomial.Jacobian

public section

open Classical Topology

namespace HodgeAtoms

/-- The polynomial map packing free coordinates with relation values is a local
homeomorphism at a zero where the Jacobian minor is invertible (holomorphic IFT). -/
@[blueprint "psi_local_biholomorphism"]
theorem psiLocalBiholomorphism
    {n k : ℕ} (g : Fin k → MvPolynomial (ULift.{0} (Fin n)) ℂ)
    (dep : Fin k → ULift.{0} (Fin n))
    (a : ULift.{0} (Fin n) → ℂ)
    (hrel : ∀ j, MvPolynomial.eval a (g j) = 0)
    (hdet : (Matrix.of fun i j =>
        MvPolynomial.eval a (MvPolynomial.pderiv (dep i) (g j))).det ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (ULift.{0} (Fin n) → ℂ) (ULift.{0} (Fin n) → ℂ),
      a ∈ Ψ.source ∧
        (∀ x ∈ Ψ.source, ∀ j,
          (Ψ x) (dep j) = MvPolynomial.eval x (g j)) ∧
        (∀ x ∈ Ψ.source, ∀ i ∉ Set.range dep,
          (Ψ x) i = x i) ∧
        AnalyticAt ℂ (Ψ : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin n) → ℂ)) a ∧
        AnalyticAt ℂ (Ψ.symm : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin n) → ℂ)) (Ψ a) := by
  -- IFT from invertible Jacobian minor; cf. HolomorphicZeroLocusChart.ofPolynomial.
  have _ := hrel
  -- `dep` is injective: two equal dependent indices give two equal rows of the minor.
  have hinj : Function.Injective dep := by
    intro i i' h
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by funext j; simp only [Matrix.of_apply, h]))
  let ψ : (ULift.{0} (Fin n) → ℂ) → (ULift.{0} (Fin n) → ℂ) :=
    fun x => Function.extend dep (fun j => MvPolynomial.eval x (g j)) x
  have hψdep : ∀ x j, ψ x (dep j) = MvPolynomial.eval x (g j) := fun x j =>
    hinj.extend_apply _ _ _
  have hψfree : ∀ x, ∀ i ∉ Set.range dep, ψ x i = x i := fun x i hi =>
    Function.extend_apply' _ _ _ hi
  have hfunDep : ∀ j, (fun x => ψ x (dep j)) = fun x => MvPolynomial.eval x (g j) :=
    fun j => funext fun x => hψdep x j
  have hfunFree : ∀ i ∉ Set.range dep,
      (fun x => ψ x i) = (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : ULift.{0} (Fin n) => ℂ) i : (ULift.{0} (Fin n) → ℂ) → ℂ) :=
    fun i hi => funext fun x => hψfree x i hi
  -- `ψ` is analytic everywhere: each coordinate is a polynomial or a coordinate.
  have hψan : ∀ x, AnalyticAt ℂ ψ x := by
    intro x
    refine (analyticAt_pi_iff (f := fun i x => ψ x i)).2 fun i => ?_
    by_cases hi : i ∈ Set.range dep
    · obtain ⟨j, rfl⟩ := hi
      rw [hfunDep j]
      exact MvPolynomial.analyticAt_eval _ _
    · rw [hfunFree i hi]
      exact ContinuousLinearMap.analyticAt _ _
  set D := fderiv ℂ ψ a with hDdef
  have hD : HasFDerivAt ψ D a := (hψan a).differentiableAt.hasFDerivAt
  have hDcoord : ∀ i, HasFDerivAt (fun x => ψ x i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ULift.{0} (Fin n) => ℂ) i).comp D) a :=
    fun i => (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ULift.{0} (Fin n) => ℂ) i).hasFDerivAt.comp a hD
  have hDdep : ∀ v j, D v (dep j) =
      ∑ l, MvPolynomial.eval a (MvPolynomial.pderiv l (g j)) * v l := by
    intro v j
    have h1 := hDcoord (dep j)
    rw [hfunDep j] at h1
    have h2 := h1.unique (MvPolynomial.hasFDerivAt_eval (g j) a)
    have h3 := congrArg (fun T : (ULift.{0} (Fin n) → ℂ) →L[ℂ] ℂ => T v) h2
    simpa [sum_apply, smul_eq_mul] using h3
  have hDfree : ∀ v, ∀ i ∉ Set.range dep, D v i = v i := by
    intro v i hi
    have h1 := hDcoord i
    rw [hfunFree i hi] at h1
    have h2 := h1.unique (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ULift.{0} (Fin n) => ℂ) i).hasFDerivAt
    exact congrArg (fun T : (ULift.{0} (Fin n) → ℂ) →L[ℂ] ℂ => T v) h2
  -- The derivative is injective: free coordinates vanish, then the minor kills the rest.
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hfree : ∀ i ∉ Set.range dep, v i = 0 := fun i hi => by
      rw [← hDfree v i hi, hv]; rfl
    have hw : (fun i => v (dep i)) = 0 := by
      apply Matrix.eq_zero_of_vecMul_eq_zero hdet
      funext j
      have h1 := hDdep v j
      rw [hv] at h1
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [Fintype.sum_of_injective dep hinj _
        (fun l => MvPolynomial.eval a (MvPolynomial.pderiv l (g j)) * v l)
        (fun l hl => by simp [hfree l hl]) (fun i => mul_comm _ _)]
      exact h1.symm
    funext l
    by_cases hl : l ∈ Set.range dep
    · obtain ⟨i, rfl⟩ := hl
      exact congrFun hw i
    · exact hfree l hl
  let L : (ULift.{0} (Fin n) → ℂ) ≃L[ℂ] (ULift.{0} (Fin n) → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (D : (ULift.{0} (Fin n) → ℂ) →ₗ[ℂ] (ULift.{0} (Fin n) → ℂ))
      hDinj).toContinuousLinearEquiv
  have hLD : (L : (ULift.{0} (Fin n) → ℂ) →L[ℂ] (ULift.{0} (Fin n) → ℂ)) = D :=
    ContinuousLinearMap.ext fun _ => rfl
  have hstrict : HasStrictFDerivAt ψ
      (L : (ULift.{0} (Fin n) → ℂ) →L[ℂ] (ULift.{0} (Fin n) → ℂ)) a := by
    rw [hLD, hDdef]
    exact (hψan a).hasStrictFDerivAt
  refine ⟨hstrict.toOpenPartialHomeomorph ψ, hstrict.mem_toOpenPartialHomeomorph_source,
    ?_, ?_, ?_, ?_⟩
  · intro x _ j
    rw [hstrict.toOpenPartialHomeomorph_coe]
    exact hψdep x j
  · intro x _ i hi
    rw [hstrict.toOpenPartialHomeomorph_coe]
    exact hψfree x i hi
  · rw [hstrict.toOpenPartialHomeomorph_coe]
    exact hψan a
  · rw [hstrict.toOpenPartialHomeomorph_coe]
    have h := hstrict.analyticAt_localInverse (hψan a)
    rwa [HasStrictFDerivAt.localInverse_def] at h

end HodgeAtoms
