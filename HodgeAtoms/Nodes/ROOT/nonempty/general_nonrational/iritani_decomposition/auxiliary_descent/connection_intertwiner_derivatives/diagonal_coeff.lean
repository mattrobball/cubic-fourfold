module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_extract.raw_scalar_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.general_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.derivation_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.curve_factor_shift

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A continuous derivation of a presented cone-bulk completion that is diagonal on scalar
coefficients and curve monomials and kills the bulk generators multiplies every cone-bulk
coefficient by the sum of the two multipliers. -/
theorem coneBulk_derivation_coefficient
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {T : Type} [Ring T] [Algebra R T] [TopologicalSpace T]
    (e : T ≃ₐ[R] degreewiseBulkCoordinateCompletion data.quotData)
    (he : @Continuous _ _ _ (degreewiseCompletionTopology data.quotData) e)
    (hes : @Continuous _ _ (degreewiseCompletionTopology data.quotData) _ e.symm)
    (D : T →ₗ[R] T) (hDcont : Continuous D)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (φ : S →ₗ[R] S) (hφ : ∀ (w : ℤ) (s : S), s ∈ GS w → φ s ∈ GS w) (χ : M → R)
    (s : S → T) (Q : M → T) (b : {a : ℕ // 0 < a} → T)
    (hs : ∀ f, e (s f) = degreewiseCompletionCanonicalMap data.quotData
      ((f ⊗ₜ[R] 1) ⊗ₜ[R] 1))
    (hQ : ∀ c, e (Q c) = degreewiseCompletionCanonicalMap data.quotData
      ((1 ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1))
    (hb : ∀ k, e (b k) = degreewiseCompletionCanonicalMap data.quotData
      ((1 ⊗ₜ[R] 1) ⊗ₜ[R] natBulkGenerator R d k))
    (hDs : ∀ f, D (s f) = s (φ f)) (hDQ : ∀ c, D (Q c) = χ c • Q c) (hDb : ∀ k, D (b k) = 0)
    (σ : ℕ → ℤ → S →ₗ[R] R) (μ : ℕ → ℤ → R)
    (hσ : ∀ j t f, σ j t (φ f) = μ j t * σ j t f)
    (x : T) (q : M)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (t : ℤ) :
    σ j t (coneBulkCoefficient data q mb (e (D x))) =
      (μ j t + χ q) * σ j t (coneBulkCoefficient data q mb (e x)) := by
  classical
  let Dm : AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M :=
    (AddMonoidAlgebra.basis M R).constr R (fun c => χ c • AddMonoidAlgebra.single c (1 : R))
  have hDm : ∀ c, Dm (AddMonoidAlgebra.single c (1 : R)) =
      χ c • AddMonoidAlgebra.single c (1 : R) := by
    intro c
    have h := (AddMonoidAlgebra.basis M R).constr_basis R
      (fun c => χ c • AddMonoidAlgebra.single c (1 : R)) c
    rwa [AddMonoidAlgebra.basis_apply] at h
  have hDm_coeff : ∀ (m : AddMonoidAlgebra R M) (q' : M),
      (Dm m).coeff q' = χ q' * m.coeff q' := by
    intro m q'
    induction m using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, hx, hy, mul_add]
    | single c r =>
      have h1 : AddMonoidAlgebra.single c r = r • AddMonoidAlgebra.single c (1 : R) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, hDm]
      by_cases hc : c = q'
      · subst hc
        simp [mul_comm]
      · simp [hc]
  let E0 : degreewiseBulkCoordinateCompletion data.quotData →ₗ[R]
      degreewiseBulkCoordinateCompletion data.quotData :=
    e.toLinearMap.comp (D.comp e.symm.toLinearMap)
  have hE0e : ∀ y : T, E0 (e y) = e (D y) := by
    intro y
    change e (D (e.symm (e y))) = e (D y)
    rw [AlgEquiv.symm_apply_apply]
  have hE0mul : ∀ y y', E0 (y * y') = E0 y * y' + y * E0 y' := by
    intro y y'
    change e (D (e.symm (y * y'))) = e (D (e.symm y)) * y' + y * e (D (e.symm y'))
    rw [map_mul e.symm, hmul, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  let Ψ := TensorProduct.map (TensorProduct.map φ (LinearMap.id :
        AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M))
        (LinearMap.id : NatBulkSuperPolynomialAlgebra R d →ₗ[R] _) +
      TensorProduct.map (TensorProduct.map (LinearMap.id : S →ₗ[R] S) Dm)
        (LinearMap.id : NatBulkSuperPolynomialAlgebra R d →ₗ[R] _)
  have hcan : ∀ p, E0 (degreewiseCompletionCanonicalMap data.quotData p) =
      degreewiseCompletionCanonicalMap data.quotData (Ψ p) := by
    intro p
    refine derivation_canonical_cone_bulk d (degreewiseCompletionCanonicalMap data.quotData) E0
      hE0mul φ χ Dm hDm ?_ ?_ ?_ p
    · intro f
      rw [← hs, hE0e, hDs, hs]
    · intro c
      rw [← hQ, hE0e, hDQ, map_smul]
    · intro k
      rw [← hb, hE0e, hDb, map_zero]
  have hcont : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) E0 := by
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    exact he.comp (hDcont.comp hes)
  have hshift := coneBulkRaw_scalarShift data φ 0 (fun w f hf => by simpa using hφ w f hf)
  have hcurve := coneBulkRaw_curveShift data χ Dm hDm_coeff
  have hmain := degreewiseCompletion_coeff_formula data Ψ
    (fun w y hy => Submodule.add_mem _ (by simpa using hshift.1 w y hy) (hcurve.1 w y hy))
    (fun n y hy => Submodule.add_mem (data.J n) (hshift.2 n y hy) (hcurve.2 n y hy))
    E0 hcont hcan σ (fun q' _ j' t' => μ j' t' + χ q')
    (fun q' mb' => ⟨φ + χ q' • LinearMap.id, fun p => by
      change coneTensorCoefficient d q' mb' (Ψ p) =
        φ (coneTensorCoefficient d q' mb' p) + χ q' • coneTensorCoefficient d q' mb' p
      induction p using TensorProduct.inductionOn with
      | add y y' hy hy' =>
        simp only [map_add, hy, hy', smul_add]
        abel
      | tmul α bb =>
        induction α using TensorProduct.inductionOn with
        | add y y' hy hy' =>
          simp only [TensorProduct.add_tmul, map_add, hy, hy', smul_add]
          abel
        | tmul f m =>
          simp only [Ψ, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
            coneTensorCoefficient_tmul, hDm_coeff, map_smul]
          module,
      fun j' t' f => by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
          hσ, smul_eq_mul, add_mul]⟩)
  have h := hmain.1 (e x) q mb j t
  rwa [hE0e] at h

end HodgeAtoms
