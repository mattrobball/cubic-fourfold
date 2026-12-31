module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.finite_approximation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.monomial_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_support_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api

/-!
A continuous algebra map of completed cone-bulk rings that keeps scalars and curve monomials and
sends every bulk variable to a series in finitely many variables has all its values there.
-/

public section

open scoped BigOperators TensorProduct DirectSum

set_option quotPrecheck false
set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Idx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "Scal[" data "," s "]" =>
  degreewiseCompletionCanonicalMap (data).quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)
local notation "Curve[" data "," β "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1)
local notation "Bulk[" data "," d "," a "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)

/-- An element whose only bulk exponent is zero uses only the selected variables. -/
private theorem mem_finite_of_empty
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) (coords : Finset Pos)
    (x : coneBulkCompletedAlgebra data)
    (h : ∀ β (ν : Idx[d]), ν ≠ (0, ∅) → coneBulkCoefficient data β ν x = 0) :
    x ∈ finiteConeBulkCompletion data coords := by
  refine (mem_finiteConeBulkCompletion data coords x).2 fun β ν hν => h β ν ?_
  rintro rfl
  simp at hν

/-- The values of a continuous substitution lie in the finite completion as soon as the values
of the bulk variables do. -/
theorem finiteSlice_substitution_mem_values
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM degMτ : M →+ ℤ} {wt wtτ : M →+ ℝ} {d dτ : Pos → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (dataτ : ConeBulkCompletionData ℂ S GS M degMτ wtτ dτ) (coords : Finset Pos)
    (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    (hσs : ∀ s, σ Scal[data,s] = Scal[dataτ,s])
    (hσQ : ∀ β, σ Curve[data,β] = Curve[dataτ,β])
    (hσb : ∀ a, σ Bulk[data,d,a] ∈ finiteConeBulkCompletion dataτ coords)
    (htr : ∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x))
    (x : coneBulkCompletedAlgebra data) : σ x ∈ finiteConeBulkCompletion dataτ coords := by
  classical
  have hone : (1 : coneBulkCompletedAlgebra dataτ) ∈ finiteConeBulkCompletion dataτ coords := by
    refine mem_finite_of_empty dataτ coords _ fun β ν hν => ?_
    rw [coneBulkCoefficient_one_eq_ite, ite_eq_right (fun h => hν h.2)]
  let T : Subalgebra ℂ (coneBulkCompletedAlgebra dataτ) :=
    { carrier := finiteConeBulkCompletion dataτ coords
      mul_mem' := fun {a b} ha hb => finiteConeBulkSupportMul dataτ coords a b ha hb
      one_mem' := hone
      zero_mem' := (mem_finiteConeBulkCompletion dataτ coords _).2 fun β ν _ => map_zero _
      add_mem' := fun {a b} ha hb => (mem_finiteConeBulkCompletion dataτ coords _).2 fun β ν hν => by
        rw [map_add, (mem_finiteConeBulkCompletion dataτ coords a).1 ha β ν hν,
          (mem_finiteConeBulkCompletion dataτ coords b).1 hb β ν hν, add_zero]
      algebraMap_mem' := fun c => (mem_finiteConeBulkCompletion dataτ coords _).2 fun β ν hν => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul,
          (mem_finiteConeBulkCompletion dataτ coords 1).1 hone β ν hν, smul_zero] }
  have hS : ∀ s, Scal[dataτ,s] ∈ T := by
    intro s
    refine mem_finite_of_empty dataτ coords _ fun β ν hν => ?_
    have h := coneBulkCoefficient_monomial dataτ s 0 (0, ∅) β ν
    have h1 : Curve[dataτ,(0 : M)] = 1 :=
      (degreewiseCompletionCanonicalMap dataτ.quotData).toRingHom.map_one
    rw [h1] at h
    simp only [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one] at h
    rw [h, ite_eq_right (fun e => hν (congrArg Prod.snd e))]
  have hQ : ∀ β', Curve[dataτ,β'] ∈ T := by
    intro β'
    refine mem_finite_of_empty dataτ coords _ fun β ν hν => ?_
    have h := coneBulkCoefficient_monomial dataτ 1 β' (0, ∅) β ν
    have h1 : Scal[dataτ,(1 : S)] = 1 :=
      (degreewiseCompletionCanonicalMap dataτ.quotData).toRingHom.map_one
    rw [h1] at h
    simp only [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one,
      one_mul] at h
    rw [h, ite_eq_right (fun e => hν (congrArg Prod.snd e))]
  refine (mem_finiteConeBulkCompletion dataτ coords (σ x)).2 fun β ν hν => ?_
  obtain ⟨m, hm⟩ := htr (coneBulkCoefficientLevel wtτ β ν)
  obtain ⟨s, hs, -⟩ := coneBulk_exists_finite_approximation data x m 0
  have hz := hm _ hs
  rw [map_sub] at hz
  have key : ∀ y, ConeBulkTruncationZero dataτ (coneBulkCoefficientLevel wtτ β ν) (σ x - y) →
      coneBulkCoefficient dataτ β ν (σ x) = coneBulkCoefficient dataτ β ν y := by
    intro y hy
    rw [← sub_eq_zero, ← map_sub, coneBulkCoefficient_eq_levelLift]
    exact degreewiseCompletionLevelLift_eq_zero_of_forall_limπ dataτ.quotData _
      (coneTensorCoefficient_eq_zero_of_mem dataτ β ν) _
      fun w => coneBulkTruncationZero_component dataτ _ _ hy w
  rw [key _ hz]
  refine (mem_finiteConeBulkCompletion dataτ coords _).1 ?_ β ν hν
  change _ ∈ T
  rw [Finsupp.sum, map_sum]
  refine Subalgebra.sum_mem _ fun t _ => ?_
  rw [map_mul, map_mul, map_mul, hσs, hσQ, map_list_prod, map_list_prod]
  refine T.mul_mem (T.mul_mem (hS _) (hQ _)) (T.mul_mem ?_ ?_)
  · refine Subalgebra.list_prod_mem _ fun y hy => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
    obtain ⟨a, -, rfl⟩ := hy
    rw [map_pow]
    exact T.pow_mem (hσb _) _
  · refine Subalgebra.list_prod_mem _ fun y hy => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
    obtain ⟨a, -, rfl⟩ := hy
    exact hσb _

/-- The previous statement for the named Laurent generators and a substitution that sends the bulk
variables to combinations of finitely many elements of the finite completion. -/
theorem finiteSlice_substitution_mem
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (M : Type) [AddCommMonoid M] (degM degMτ : M →+ ℤ) (wt wtτ : M →+ ℝ) (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degMτ wtτ dτ)
    {K J : Type} [Fintype K] (enum : Pos ≃ J) (coords : K → J →₀ ℂ) (cs : Finset Pos) :
    letI := laur.2.1
    letI := laur.2.2.1
    ∀ (v : K → coneBulkCompletedAlgebra dataτ)
      (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ),
    (∀ i, v i ∈ finiteConeBulkCompletion dataτ cs) →
    (∀ s, σ (laurentConeBulkScalar degA laur M degM wt d data s) =
      laurentConeBulkScalar degA laur M degMτ wtτ dτ dataτ s) →
    (∀ β, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.1 β) =
      (laurentConeBulkGenerators degA laur M degMτ wtτ dτ dataτ).2.2.1 β) →
    (∀ a, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.2 a) =
      ∑ i, coords i (enum a) • v i) →
    (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
    ∀ x, σ x ∈ finiteConeBulkCompletion dataτ cs := by
  let := laur.2.1
  let := laur.2.2.1
  intro v σ hv hσs hσQ hσb htr
  refine finiteSlice_substitution_mem_values data dataτ cs σ ?_ ?_ ?_ htr
  · intro s
    exact ((congrArg σ (laurentConeBulkScalar_apply degA laur M degM wt d data s)).symm.trans
      (hσs s)).trans (laurentConeBulkScalar_apply degA laur M degMτ wtτ dτ dataτ s)
  · intro β
    exact ((congrArg σ (laurentConeBulkGenerators_curve degA laur M degM wt d data β)).symm.trans
      (hσQ β)).trans (laurentConeBulkGenerators_curve degA laur M degMτ wtτ dτ dataτ β)
  · intro a
    rw [(congrArg σ (laurentConeBulkGenerators_bulk degA laur M degM wt d data a)).symm.trans
      (hσb a)]
    refine (mem_finiteConeBulkCompletion dataτ cs _).2 fun β ν hν => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, (mem_finiteConeBulkCompletion dataτ cs (v i)).1 (hv i) β ν hν, smul_zero]

end HodgeAtoms
