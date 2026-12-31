module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient.completion_discard

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The case of `coneBulkCoefficient_bulkFreeSubstitution_discard` in which the algebra is the completion. -/
private theorem coneBulkCoefficient_discard_of_canonical
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {τ : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData)}
    (hτ : τ = degreewiseCompletionTopology data.quotData)
    {z a : degreewiseBulkCoordinateCompletion data.quotData}
    {Q : C → degreewiseBulkCoordinateCompletion data.quotData}
    {b : {k : ℕ // 0 < k} → degreewiseBulkCoordinateCompletion data.quotData}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ (degreewiseBulkCoordinateCompletion data.quotData)) τ z a Q b)
    (hQ : Q = (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1)
    (hb : b = (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2)
    (ops : @LaurentConeBulkOperators (degreewiseBulkCoordinateCompletion data.quotData)
      _ _ τ C _ d z a Q b)
    (discard : Set {k : ℕ // 0 < k}) [DecidablePred (· ∈ discard)]
    (σ : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData)
    (hσ : @IsBulkFreeSubstitution _ _ _ τ _ _ d z a Q b ops σ
      (fun k => if k ∈ discard then 0 else b k))
    (c : C) (J : {a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ)
    (hJ : ∀ i ∈ J.support, i.1 ∉ discard)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkCoefficient data c (J, ∅) (σ x) = coneBulkCoefficient data c (J, ∅) x := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  have hbk : ∀ k, b k = degreewiseCompletionCanonicalMap data.quotData
      (((1 : laur.1) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k) :=
    fun k => (congrFun hb k).trans (laurentConeBulkGenerators_bulk degA laur C degC wt d data k)
  have hQc : ∀ q, σ (degreewiseCompletionCanonicalMap data.quotData
      (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] 1)) =
      degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
    intro q
    have h := (congrFun hQ q).trans (laurentConeBulkGenerators_curve degA laur C degC wt d data q)
    rw [← h]
    exact hσ.1.2.2.2.1 q
  have hs : ∀ s : laur.1, σ (degreewiseCompletionCanonicalMap data.quotData
      ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) =
      degreewiseCompletionCanonicalMap data.quotData
        ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) := by
    intro s
    rw [← laurentConeBulkScalar_apply degA laur C degC wt d data s]
    exact @IsBulkFreeSubstitution.actualScalar_eq _ _ _ τ _ _ _ _ _ _ _ ops σ _ hσ degA hdegA laur
      degC wt data (laurentConeBulkScalar degA laur C degC wt d data) hcoords HEq.rfl s
  subst hτ
  refine coneBulkCoefficient_discard data discard σ hσ.1.1 ?_ ?_ ?_ c J hJ x
  · intro s m
    induction m using AddMonoidAlgebra.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
    | add m₁ m₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
    | single q r =>
      have hsplit : degreewiseCompletionCanonicalMap data.quotData
          ((s ⊗ₜ[ℂ] AddMonoidAlgebra.single q r) ⊗ₜ[ℂ] 1) =
          degreewiseCompletionCanonicalMap data.quotData
            (((r • s) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) *
          degreewiseCompletionCanonicalMap data.quotData
            (((1 : laur.1) ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
        rw [← map_mul]
        refine congrArg _ ?_
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, mul_one, TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul,
          mul_one]
      rw [hsplit, map_mul, hs, hQc]
  · intro k hk
    rw [← hbk k]
    exact (hσ.1.2.2.2.2 k).trans (ite_eq_left hk)
  · intro k hk
    rw [← hbk k]
    exact (hσ.1.2.2.2.2 k).trans (ite_eq_right hk)

/-- On an algebra `A` presented as the completed Laurent cone-and-bulk algebra, a bulk-free
substitution which sets the bulk variables with labels in `discard` to zero and fixes the other
ones does not change the coefficient at a curve class and an even bulk monomial in the other
variables. -/
theorem coneBulkCoefficient_bulkFreeSubstitution_discard
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ C _ d z a Q b)
    (discard : Set {k : ℕ // 0 < k}) [DecidablePred (· ∈ discard)]
    (σ : A →ₐ[ℂ] A)
    (hσ : @IsBulkFreeSubstitution A _ _ τ _ _ d z a Q b ops σ
      (fun k => if k ∈ discard then 0 else b k))
    (c : C) (J : {a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ)
    (hJ : ∀ i ∈ J.support, i.1 ∉ discard) (x : A) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkCoefficient data c (J, ∅) ((eqToIso hA).toAlgEquiv (σ x)) =
      coneBulkCoefficient data c (J, ∅) ((eqToIso hA).toAlgEquiv x) := by
  subst hA
  obtain ⟨-, hτ, -, -, hQ, hb⟩ := id hcoords
  exact coneBulkCoefficient_discard_of_canonical degA hdegA laur C degC wt d data
    (eq_of_heq hτ) hcoords (eq_of_heq hQ) (eq_of_heq hb) ops discard σ hσ c J hJ x

/-- The scalar Laurent coefficient at a monomial in retained even variables is unchanged by a
bulk-free substitution which sets the discarded bulk variables to zero. The cone of curve
classes may be given under two equal names `C` and `C'`. -/
theorem laurentCoefficient_bulkFreeSubstitution_discard
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {Amb : Type} [AddCommMonoid Amb] {C C' : AddSubmonoid Amb} (hC : C = C') (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    {τ : TopologicalSpace A} {z a : A} {Q : C' → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a
      (fun q => Q ⟨q.1, hC ▸ q.2⟩) b)
    (ops : @LaurentConeBulkOperators A _ _ τ C' _ d z a Q b)
    (discard : Set {k : ℕ // 0 < k}) [DecidablePred (· ∈ discard)]
    (σ : A →ₐ[ℂ] A)
    (hσ : @IsBulkFreeSubstitution A _ _ τ _ _ d z a Q b ops σ
      (fun k => if k ∈ discard then 0 else b k))
    {V : Type} (label : V → {k : ℕ // 0 < k}) (heven : ∀ i, Even (d (label i)))
    (hkeep : ∀ i, label i ∉ discard) (J : V →₀ ℕ) (c : C) (k : ℤ) (x : A) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laur.2.2.2.2.1.2.2 0 k (coneBulkCoefficient data c (J.mapDomain (fun i =>
        (⟨label i, heven i⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})), ∅)
        ((eqToIso hA).toAlgEquiv (σ x))) =
      laur.2.2.2.2.1.2.2 0 k (coneBulkCoefficient data c (J.mapDomain (fun i =>
        (⟨label i, heven i⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})), ∅)
        ((eqToIso hA).toAlgEquiv x)) := by
  classical
  subst hC
  refine congrArg _ (coneBulkCoefficient_bulkFreeSubstitution_discard degA hdegA laur C degC wt d
    data hA hcoords ops discard σ hσ c _ (fun i hi => ?_) x)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
  exact hkeep j

end HodgeAtoms
