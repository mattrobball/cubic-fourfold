module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_separately_continuous_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.laurent_derivation_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_euler

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The parity operator of a Laurent cone-and-bulk completion fixes every element that all bulk
derivatives kill. -/
theorem parity_eq_self_of_bulkDerivative_eq_zero {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) (x : T)
    (hx : ∀ k, ops.bulkDerivative k x = 0) : ops.parity x = x := by
  obtain ⟨degA, hdegA, laur, -, degC, wt, -, data, -, s, -, -,
    hcoords, hscalar, -, hpar, -, hbulk, -⟩ := ops.actual
  have : T2Space T := bulkFreeSubstitutionActualT2 data.quotData hcoords.1 hcoords.2.1
  have hcl := mem_closure_adjoin_of_forall_derivative_eq_zero degA laur degC wt data s hcoords
    hscalar ops.parity ops.bulkDerivative ops.bulkDerivative_continuous ops.bulkDerivative_mul
    hbulk ops.bulkDerivative_Q ops.bulkDerivative_b ops.parity_b x hx
  have hle : Algebra.adjoin ℂ (Set.range s ∪ Set.range Q) ≤
      AlgHom.equalizer ops.parity (AlgHom.id ℂ T) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨c, rfl⟩)
    · exact hpar f
    · exact ops.parity_Q c
  exact closure_minimal (s := (Algebra.adjoin ℂ (Set.range s ∪ Set.range Q) : Set T))
    (t := {y | ops.parity y = y}) (fun y hy => hle hy)
    (isClosed_eq ops.parity_continuous continuous_id) hcl

/-- Every bulk derivative of a Laurent cone-and-bulk completion kills the Laurent scalars of every
presentation of it. -/
theorem bulkDerivative_canonicalScalar_eq_zero
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    ∀ (ops : LaurentConeBulkOperators (degreewiseBulkCoordinateCompletion data.quotData) C d
        (laurentConeBulkGenerators degA laur C degC wt d data).1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2)
      (l : {k : ℕ // 0 < k}) (f : laur.1),
      ops.bulkDerivative l (laurentConeBulkScalar degA laur C degC wt d data f) = 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  intro ops l f
  have hbf : IsBulkFreeSubstitution ops ops.parity
      (fun k => (-1 : ℂ) ^ d k • (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 k) :=
    ⟨⟨ops.parity_continuous, ops.parity_z, ops.parity_a, ops.parity_Q, ops.parity_b⟩,
      parity_eq_self_of_bulkDerivative_eq_zero ops⟩
  let s : laur.1 → degreewiseBulkCoordinateCompletion data.quotData :=
    laurentConeBulkScalar degA laur C degC wt d data
  have hpar : ∀ u, ops.parity (s u) = s u := fun u =>
    hbf.actualScalar_eq degA hdegA laur degC wt data s
      ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ HEq.rfl u
  let t : laur.1 →ₗ[ℂ] degreewiseBulkCoordinateCompletion data.quotData :=
    (degreewiseCompletionCanonicalMap data.quotData).toLinearMap ∘ₗ
      (TensorProduct.mk ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C)
        (MvPolynomial {n // Even (d n)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({n // Odd (d n)} →₀ ℂ))).flip 1 ∘ₗ
        (TensorProduct.mk ℂ laur.1 (AddMonoidAlgebra ℂ C)).flip 1
  have ht : ∀ u, t u = s u := fun u =>
    (laurentConeBulkScalar_apply degA laur C degC wt d data u).symm
  have htmul : ∀ u v : laur.1, t (u * v) = t u * t v := by
    intro u v
    have h := map_mul (degreewiseCompletionCanonicalMap data.quotData)
      ((u ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : MvPolynomial {n // Even (d n)} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({n // Odd (d n)} →₀ ℂ)))
      ((v ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : MvPolynomial {n // Even (d n)} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({n // Odd (d n)} →₀ ℂ)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      one_mul] at h
    exact h
  have hD : ∀ u v : laur.1, ops.bulkDerivative l (t (u * v)) =
      ops.bulkDerivative l (t u) * t v + t u * ops.bulkDerivative l (t v) := by
    intro u v
    have hif : (if Odd (d l) then ops.parity (t u) else t u) = t u := by
      rw [ht, hpar, ite_self]
    rw [htmul, ops.bulkDerivative_mul, hif]
  change ops.bulkDerivative l (s f) = 0
  rw [← ht]
  refine coneBulkCoefficient_separation data _ (fun c mb => ?_)
  let ψ : laur.1 →ₗ[ℂ] laur.1 := coneBulkCoefficient data c mb ∘ₗ ops.bulkDerivative l ∘ₗ t
  obtain ⟨hzg, hag⟩ := laurentConeBulkGenerators_z_a degA laur C degC wt d data
  have hz := (congrArg (fun y => ops.bulkDerivative l y) hzg).symm.trans (ops.bulkDerivative_z l)
  have ha := (congrArg (fun y => ops.bulkDerivative l y) hag).symm.trans (ops.bulkDerivative_a l)
  have h0 : ∀ y, ops.bulkDerivative l y = 0 →
      coneBulkCoefficient data c mb (ops.bulkDerivative l y) = 0 := fun y hy => by
    rw [hy, map_zero]
  refine laurentDerivation_eq_zero_of_kills_z_a degA hdegA laur ψ (fun u v => ?_)
    (h0 _ hz) (h0 _ ha) f
  change coneBulkCoefficient data c mb (ops.bulkDerivative l (t (u * v))) =
    coneBulkCoefficient data c mb (ops.bulkDerivative l (t u)) * v +
      u * coneBulkCoefficient data c mb (ops.bulkDerivative l (t v))
  rw [hD, map_add]
  exact congrArg₂ (· + ·) (coneBulkCoefficient_scalar_both data c mb v _).2
    (coneBulkCoefficient_scalar_both data c mb u _).1

/-- On a presented Laurent cone-and-bulk completion there are numbers `N k mb`, for every
nonconstant bulk monomial `mb` not all zero, such that the coefficient of `b_k ∂_k x` at `mb` and
any curve class is `N k mb` times the one of `x`. -/
theorem exists_exponent_coneBulkCoefficient_mul_bulkDerivative
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data),
      ∃ N : {k : ℕ // 0 < k} → (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) → ℕ,
        (∀ mb ≠ (0, ∅), ∃ k, N k mb ≠ 0) ∧ ∀ k c mb (x : A),
          coneBulkCoefficient data c mb
              ((eqToIso h).toAlgEquiv (b k * ops.bulkDerivative k x)) =
            (N k mb : ℂ) • coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x) := by
  classical
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  have he : ∀ y, (eqToIso h).toAlgEquiv y = y := fun _ => rfl
  let : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  have hs : ∀ (k : {k : ℕ // 0 < k}) (f : laur.1), ops.bulkDerivative k
      (degreewiseCompletionCanonicalMap data.quotData ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = 0 := by
    intro k f
    rw [← laurentConeBulkScalar_apply degA laur C degC wt d data f]
    exact bulkDerivative_canonicalScalar_eq_zero degA hdegA laur C degC wt d data ops k f
  have hQ : ∀ (k : {k : ℕ // 0 < k}) (c : C), ops.bulkDerivative k
      (degreewiseCompletionCanonicalMap data.quotData
        ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single c 1) ⊗ₜ[ℂ] 1)) = 0 := by
    intro k c
    rw [← laurentConeBulkGenerators_curve degA laur C degC wt d data c]
    exact ops.bulkDerivative_Q k c
  obtain ⟨N, hN, hk⟩ := exists_exponent_coefficient_mul_derivative_eq
    (degreewiseCompletionCanonicalMap data.quotData) ops.parity ops.bulkDerivative
    (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2
    (fun l => (laurentConeBulkGenerators_bulk degA laur C degC wt d data l).symm)
    ops.bulkDerivative_mul hs hQ ops.bulkDerivative_b ops.parity_b
  refine ⟨N, hN, fun k c mb x => ?_⟩
  rw [he, he]
  let : TopologicalSpace laur.1 := ⊥
  have : DiscreteTopology laur.1 := ⟨rfl⟩
  have hcoef : Continuous (coneBulkCoefficient data c mb) := by
    have h := degreewiseCompletionLevelLift_continuous data.quotData _ _
      (coneTensorCoefficient_eq_zero_of_mem data c mb)
    exact (funext fun y => coneBulkCoefficient_eq_levelLift data c mb y) ▸ h
  have hdense : DenseRange (degreewiseCompletionCanonicalMap data.quotData) :=
    (degreewiseCompletionDenseRange data.quotData).2
  exact congrFun (hdense.equalizer
    (hcoef.comp (((degreewiseCompletionSeparatelyContinuousMul data.quotData).1 _).comp
      (ops.bulkDerivative_continuous k)))
    (continuous_of_discreteTopology.comp hcoef) (funext (hk k c mb (coneBulkCoefficient data c mb)
      (finiteConeBulkCoefficientCanonical data c mb)))) x

end HodgeAtoms
