module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_separately_continuous_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_polynomial_generators_adjoin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.cone_bulk_raw_polynomial_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_support_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration.api.ideal_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.cone_bulk_curve_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_degree_piece
import TauCeti.RingTheory.GradedAlgebra.Generators
import TauCeti.RingTheory.GradedAlgebra.DirectSum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.cone_bulk_parity_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.bulk_basis_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import TauCeti.Algebra.DirectSum.Internal
import Mathlib.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Classical

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}

open scoped TensorProduct DirectSum

/-- A linear test with kernel exactly the level ideal detects all degree components
at that level, since the ideal is homogeneous. -/
private theorem levelLift_detects_components
    {R P N : Type} [CommRing R] [Ring P] [Algebra R P] [AddCommGroup N] [Module R N]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (Q : QuotientComponentProductData G K J alg mul) (n : ℕ) (f : P →ₗ[R] N)
    (hf : ∀ y ∈ J n, f y = 0) (hker : ∀ y, f y = 0 → y ∈ J n)
    (x : degreewiseBulkCoordinateCompletion Q)
    (hx : degreewiseCompletionLevelLift Q n f hf x = 0) (w : ℤ) :
    (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q x w) = 0 := by
  let supp := (show ⨁ i : ℤ, ↥((Q.quotientTower i).lim) from x).support
  by_cases hw : w ∈ supp
  · choose r hr using fun i => degreewiseCompletion_exists_rep Q n i
      (degreewiseCompletionComponent Q x i)
    let a : P := ∑ i ∈ supp, (r i : P)
    have ha : a ∈ J n := hker a
      ((degreewiseCompletionLevelLift_eq_sum_rep Q x r hr (le_refl n) f hf).symm.trans hx)
    let : DirectSum.Decomposition G := Q.internal.chooseDecomposition
    have hmem : (DirectSum.decompose G a w : P) ∈ J n := Q.homogeneous n w ha
    have heq : (DirectSum.decompose G a w : P) = (r w : P) := by
      calc
        _ = ∑ i ∈ supp, (DirectSum.decompose G (r i : P) w : P) :=
          DirectSum.coe_decompose_sum G supp (fun i => (r i : P)) w
        _ = (DirectSum.decompose G (r w : P) w : P) :=
          Finset.sum_eq_single_of_mem w hw fun i _ hi => DirectSum.decompose_of_mem_ne G (r i).2 hi
        _ = _ := DirectSum.decompose_of_mem_same G (r w).2
    rw [heq] at hmem
    have hmk := (Submodule.Quotient.mk_eq_zero _).mpr ((Q.kernel_iff w n (r w)).mpr hmem)
    rw [TauCeti.ModuleTower.limπ_apply]
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) n).injective
    rw [hr w, hmk]
    exact (map_zero _).symm
  · have hcomp : degreewiseCompletionComponent Q x w = 0 := by
      rw [degreewiseCompletionComponent_eq_apply]
      exact DFinsupp.notMem_support_iff.mp hw
    rw [hcomp, map_zero]

local notation "BulkIdx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "Raw[" R "," S "," M "," d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
    (MvPolynomial {a : Pos // Even (d a)} R ⊗[R] ExteriorAlgebra R ({a : Pos // Odd (d a)} →₀ R)))

/-- In a quotient killing the level ideal, multiplication by a polynomial without a
constant term increases curve weight plus bulk order by at least a fixed positive gap. -/
private theorem coneBulk_raw_nilpotent
    {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    [Ring N] [Algebra R N]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (n : ℕ) (f : Raw[R,S,M,d] →ₐ[R] N) (hf : ∀ y ∈ data.J n, f y = 0)
    (hfinite : ∀ C : ℝ, {β | wt β < C}.Finite)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) (hwt : ∀ β : M, β ≠ 0 → δ ≤ wt β)
    (p : Raw[R,S,M,d]) (hp : coneTensorCoefficient (R := R) (S := S) d (0 : M) (0, ∅) p = 0) :
    ∃ k : ℕ, f p ^ (k + 1) = 0 := by
  let : Ring Raw[R,S,M,d] := Algebra.TensorProduct.instRing
  let B := (MvPolynomial.basisMonomials {a : Pos // Even (d a)} R).tensorProduct
    (Finsupp.basisSingleOne (R := R) (ι := {a : Pos // Odd (d a)})).ExteriorAlgebra
  let term : M × BulkIdx[d] → S → Raw[R,S,M,d] := fun i s =>
    (s ⊗ₜ[R] AddMonoidAlgebra.single i.1 (1 : R)) ⊗ₜ[R] B i.2
  let c : M × BulkIdx[d] → S := fun i => coneTensorCoefficient d i.1 i.2 p
  let surv : Set BulkIdx[d] :=
    {m | (∀ a, (a.1.1 ≤ n + 1 → m.1 a < n + 1) ∧ (n + 1 < a.1.1 → m.1 a = 0)) ∧
      (∀ a ∈ m.2, a.1.1 ≤ n + 1 ∧ 0 < n)}
  have hfin : surv.Finite := (superPolyBulkFiltration R d).2.2.2.2.2.2.2.1 n
  have hT := (hfinite ((n + 1 : ℕ) : ℝ)).prod hfin
  let T := hT.toFinset
  -- Expand only at the surviving indices. The remainder is killed by f.
  have hexp : f p = ∑ i ∈ T, f (term i (c i)) := by
    have hrem : p - ∑ i ∈ T, term i (c i) ∈ data.J n := by
      apply mem_level_of_coneTensorCoefficient_eq_zero data n
      intro β m hβ hm
      have hi : (β, m) ∈ T := hT.mem_toFinset.mpr ⟨hβ, hm⟩
      rw [map_sub, map_sum, Finset.sum_eq_single_of_mem (β, m) hi, sub_eq_zero]
      · simp only [term, B, coneTensorCoefficient_basis, c, and_self, ↓reduceIte]
      · intro i _ hne
        dsimp only [term, B]
        rw [coneTensorCoefficient_basis, ite_eq_right]
        exact fun h => hne (Prod.ext h.2 h.1)
    have h := hf _ hrem
    rw [map_sub, map_sum, sub_eq_zero] at h
    exact h
  let W : M × BulkIdx[d] → ℝ := fun i =>
    wt i.1 + ((i.2.1.degree + i.2.2.card : ℕ) : ℝ)
  obtain ⟨C, hC⟩ := (hT.image W).bddAbove
  have hstep (i : M × BulkIdx[d]) (hi : c i ≠ 0) : δ ≤ W i := by
    rcases i with ⟨β, e, o⟩
    change δ ≤ wt β + ((e.degree + o.card : ℕ) : ℝ)
    by_cases hβ : β = 0
    · subst β
      have hpos : 1 ≤ e.degree + o.card := by
        by_contra h
        have he := (Finsupp.degree_eq_zero_iff e).mp (by omega)
        have ho := Finset.card_eq_zero.mp (show o.card = 0 by omega)
        subst e o
        exact hi hp
      rw [map_zero, zero_add]
      exact hδone.trans (by exact_mod_cast hpos)
    · linarith only [hwt β hβ, Nat.cast_nonneg (α := ℝ) (e.degree + o.card)]
  -- Retain a monomial on the right throughout the induction, so no commutation
  -- of the odd generators is needed.
  have kill (j : ℕ) (i : M × BulkIdx[d]) (s : S)
      (h : C < (j : ℝ) * δ + W i) : f p ^ j * f (term i s) = 0 := by
    induction j generalizing i s with
    | zero =>
      rw [pow_zero, one_mul]
      apply hf
      apply coneBulk_term_mem_ideal data n s i.1 i.2
      by_cases hβ : wt i.1 < ((n + 1 : ℕ) : ℝ)
      · right
        intro hm
        have hle : W i ≤ C := hC ⟨i, ⟨hβ, hm⟩, rfl⟩
        rw [Nat.cast_zero, zero_mul, zero_add] at h
        exact not_lt_of_ge hle h
      · exact Or.inl (le_of_not_gt hβ)
    | succ j ih =>
      have hx : f p * f (term i s) = ∑ a ∈ T, f (term a (c a) * term i s) := by
        rw [hexp, Finset.sum_mul]
        simp only [map_mul]
      rw [pow_succ, mul_assoc, hx, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : c a = 0
      · simp only [ha, term, TensorProduct.zero_tmul, zero_mul, map_zero, mul_zero]
      by_cases hd : Disjoint a.2.2 i.2.2
      · let b : M × BulkIdx[d] := (a.1 + i.1, a.2.1 + i.2.1, a.2.2 ∪ i.2.2)
        have hW : W b = W a + W i := by
          simp only [W, b, map_add, Finset.card_union_of_disjoint hd, Nat.cast_add]
          ring
        have hb : C < (j : ℝ) * δ + W b := by
          rw [Nat.cast_succ, add_mul, one_mul] at h
          linarith only [h, hstep a ha, hW]
        obtain ⟨u, hu⟩ := bulkBasisMulDisjoint R d a.2 i.2 hd
        change B a.2 * B i.2 = u • B b.2 at hu
        have hmul : term a (c a) * term i s = (u : ℤ) • term b (c a * s) := by
          dsimp only [term]
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            AddMonoidAlgebra.single_mul_single, one_mul, hu, Units.smul_def]
          exact map_zsmul (TensorProduct.mk R _ _
            ((c a * s) ⊗ₜ[R] AddMonoidAlgebra.single b.1 (1 : R))) (u : ℤ) (B b.2)
        rw [hmul, map_zsmul, mul_smul_comm, ih b (c a * s) hb, smul_zero]
      · have hu := bulkBasisMulNondisjoint R d a.2 i.2 hd
        change B a.2 * B i.2 = 0 at hu
        simp only [term, Algebra.TensorProduct.tmul_mul_tmul, hu, TensorProduct.tmul_zero,
          map_zero, mul_zero]
  obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
  have hbound := (div_lt_iff₀ hδ).mp hk
  refine ⟨k, ?_⟩
  calc
    f p ^ (k + 1) = f p ^ k * (∑ i ∈ T, f (term i (c i))) := by rw [pow_succ, ← hexp]
    _ = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : c i = 0
      · simp only [hi, term, TensorProduct.zero_tmul, map_zero, mul_zero]
      exact kill k i (c i) (by linarith only [hbound, hstep i hi, hδ])

/-- A zero joint constant is nilpotent at every finite cone-bulk truncation. -/
@[blueprint "finite_bulk_evaluation_filtration"]
theorem finiteBulkEvaluationFiltration
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (dτ : Pos → ℕ)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (hpos : ∀ β, β ≠ 0 → 0 < wt β)
      (hfinite : ∀ C : ℝ, {β | wt β < C}.Finite)
      (x : coneBulkCompletedAlgebra dataτ),
      coneBulkCoefficient dataτ 0 (0, ∅) x = 0 →
      ∀ n, ∃ k : ℕ, ConeBulkTruncationZero dataτ n (x ^ k) := by
  letI := laur.commRing
  letI := laur.algebra
  intro hpos hfinite x hx n
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ β : M, β ≠ 0 → ε ≤ wt β := by
    let S : Set M := {β | β ≠ 0 ∧ wt β < 1}
    have hSfin : S.Finite := (hfinite 1).subset (by
      intro β hβ
      exact hβ.2)
    by_cases hS : S.Nonempty
    · obtain ⟨β, hβ, hmin⟩ := Set.exists_min_image S wt hSfin hS
      refine ⟨wt β, hpos β hβ.1, ?_⟩
      intro γ hγ
      by_cases hγlt : wt γ < 1
      · exact hmin γ ⟨hγ, hγlt⟩
      · exact le_trans (le_of_lt hβ.2) (le_of_not_gt hγlt)
    · refine ⟨1, by norm_num, ?_⟩
      intro γ hγ
      by_contra h
      exact hS ⟨γ, hγ, lt_of_not_ge h⟩
  obtain ⟨ε, hε, hεwt⟩ := hgap
  have hδ : 0 < min ε 1 := lt_min hε (by norm_num)
  let E := {a : Pos // Even (dτ a)}
  let O := {a : Pos // Odd (dτ a)}
  let B := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
  let P := (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
  let : Ring B := Algebra.TensorProduct.instRing
  let : Ring (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) := Algebra.TensorProduct.instRing
  let : Ring P := Algebra.TensorProduct.instRing
  let : (dataτ.J n).IsTwoSided := dataτ.quotData.twoSided n
  let f := Ideal.Quotient.mkₐ ℂ (dataτ.J n)
  have hf : ∀ y ∈ dataτ.J n, f y = 0 := fun _ hy => Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hrep : ∃ p : P, degreewiseCompletionLevelLift dataτ.quotData n f.toLinearMap hf x = f p ∧
      ∀ (β : M) (ν : (E →₀ ℕ) × Finset O),
      coneBulkCoefficientLevel wt β ν ≤ n + 2 →
      coneBulkCoefficient dataτ β ν x = coneTensorCoefficient dτ β ν p := by
    choose r hr using (fun (i : ℤ) => degreewiseCompletion_exists_rep dataτ.quotData (n + 2) i
      (degreewiseCompletionComponent dataτ.quotData x i))
    let p : P := ∑ i ∈ (show ⨁ j : ℤ, ↥((dataτ.quotData.quotientTower j).lim) from x).support,
      (r i : P)
    refine ⟨p, degreewiseCompletionLevelLift_eq_sum_rep dataτ.quotData x r hr
      (Nat.le_add_right n 2) f.toLinearMap hf, ?_⟩
    intro β ν hν
    rw [coneBulkCoefficient_eq_levelLift]
    exact degreewiseCompletionLevelLift_eq_sum_rep dataτ.quotData x r hr hν
      (coneTensorCoefficient dτ β ν) (coneTensorCoefficient_eq_zero_of_mem dataτ β ν)
  obtain ⟨p, hproj, hp⟩ := hrep
  have hlevel : coneBulkCoefficientLevel wt (0 : M) ((0 : E →₀ ℕ), (∅ : Finset O)) ≤ n + 2 := by
    apply coneBulkCoefficientLevel_le_of_surviving (0 : M) _ n
    · simp only [map_zero, Nat.cast_add, Nat.cast_one]
      positivity
    · simp
  have hpzero : coneTensorCoefficient dτ (0 : M) ((0 : E →₀ ℕ), (∅ : Finset O)) p = 0 := by
    rw [← hp 0 (0, ∅) hlevel]
    exact hx
  obtain ⟨k, hk⟩ := coneBulk_raw_nilpotent dataτ n f hf hfinite (min ε 1) hδ
    (min_le_right _ _) (fun β hβ => (min_le_left _ _).trans (hεwt β hβ)) p hpzero
  have hpow (j : ℕ) : degreewiseCompletionLevelLift dataτ.quotData n f.toLinearMap hf
      (x ^ (j + 1)) = f p ^ (j + 1) := by
    induction j with
    | zero => simpa only [zero_add, pow_one] using hproj
    | succ j ih =>
      rw [pow_succ x (j + 1), degreewiseCompletionLevelLift_mul dataτ.quotData n f hf,
        ih, hproj, pow_succ (f p) (j + 1)]
  refine ⟨k + 1, coneBulkTruncationZero_of_components dataτ n _ ?_⟩
  exact levelLift_detects_components dataτ.quotData n f.toLinearMap hf
    (fun _ hy => Ideal.Quotient.eq_zero_iff_mem.mp hy) _ ((hpow k).trans hk)

/-- The image of evaluation stays in the fixed target coordinate set. -/
@[blueprint "finite_bulk_evaluation_support"]
theorem finiteBulkEvaluationSupport
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    let E := {a : Pos // Even (d a)}
    let O := {a : Pos // Odd (d a)}
    let B := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
    let T := (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
    ∀ (coords : Finset Pos) (y : Pos → coneBulkCompletedAlgebra dataτ)
    (hmem : ∀ a, y a ∈ finiteConeBulkCompletion dataτ coords)
    (e : T →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    (heScalar : ∀ x : laur.carrier,
      e ((x ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) =
        laurentConeBulkScalar du laur M degM wt dτ dataτ x)
    (heCurve : ∀ β : M,
      e (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) =
        (laurentConeBulkGenerators du laur M degM wt dτ dataτ).2.2.1 β)
    (heBulk : ∀ a,
      e (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) = y a),
    Set.range e ⊆ finiteConeBulkCompletion dataτ coords := by
  letI := laur.commRing
  letI := laur.algebra
  dsimp only
  intro coords y hmem e heScalar heCurve heBulk
  let E := {a : Pos // Even (d a)}
  let O := {a : Pos // Odd (d a)}
  let B := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
  let T := (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
  let scalars : Set T := Set.range (fun x : laur.carrier =>
    (x ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B))
  let curves : Set T := Set.range (fun β : M =>
    (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)))
  let bulks : Set T := Set.range (fun a : Pos =>
    (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a))
  have hgen : Algebra.adjoin ℂ (scalars ∪ curves ∪ bulks) = ⊤ := by
    let S : Subalgebra ℂ T := Algebra.adjoin ℂ (scalars ∪ curves ∪ bulks)
    let P := (Polynomial ℂ ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
    let f : P →ₐ[ℂ] T := Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
        (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)
    have hraw : ∀ p : P, f p ∈ S := by
      have hle : Algebra.adjoin ℂ (coneBulkRawPolynomialGenerators ℂ M d) ≤ S.comap f := by
        apply Algebra.adjoin_le
        intro p hp
        rcases (coneBulkRawPolynomialGenerators_mem ℂ M d).1 hp with (hp | ⟨β, hp⟩) | ⟨a, hp⟩
        · subst p
          change f _ ∈ S
          have hf : f ((Polynomial.X ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) = 0 := by
            change (Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
                (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)) _ = 0
            simp only [Algebra.TensorProduct.map_tmul, Polynomial.aeval_X, AlgHom.id_apply,
              TensorProduct.zero_tmul]
          rw [hf]
          exact S.zero_mem
        · subst p
          change f _ ∈ S
          have hf : f (((1 : Polynomial ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) =
              (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) := by
            change (Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
                (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)) _ = _
            simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
          rw [hf]
          apply Algebra.subset_adjoin
          exact Or.inl (Or.inr ⟨β, rfl⟩)
        · subst p
          change f _ ∈ S
          have hf : f (((1 : Polynomial ℂ) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) =
              (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) := by
            change (Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
                (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)) _ = _
            simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
          rw [hf]
          apply Algebra.subset_adjoin
          exact Or.inr ⟨a, rfl⟩
      intro p
      apply hle
      rw [coneBulkPolynomialGeneratorsAdjoin ℂ M d]
      trivial
    rw [eq_top_iff]
    intro p hp
    clear hp
    change p ∈ S
    induction p using TensorProduct.inductionOn with
    | tmul sm b =>
      induction sm using TensorProduct.inductionOn with
      | tmul s m =>
        have hs : ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) ∈ S := by
          apply Algebra.subset_adjoin
          exact Or.inl (Or.inl ⟨s, rfl⟩)
        have hm : ((1 : laur.carrier) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b ∈ S := by
          have hm' := hraw (((1 : Polynomial ℂ) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)
          change (Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
              (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B))
            (((1 : Polynomial ℂ) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ S at hm'
          simpa only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] using hm' 
        have hfac : ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) =
            ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) *
            (((1 : laur.carrier) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) := by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hfac]
        exact S.mul_mem hs hm
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul]
        exact S.add_mem hx hy
    | add x y hx hy => exact S.add_mem hx hy
  let BT := MvPolynomial {a : Pos // Even (dτ a)} ℂ ⊗[ℂ]
    ExteriorAlgebra ℂ ({a : Pos // Odd (dτ a)} →₀ ℂ)
  have hcanon (s : laur.carrier) (m : AddMonoidAlgebra ℂ M) :
      degreewiseCompletionCanonicalMap dataτ.quotData ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] (1 : BT)) ∈
        finiteConeBulkCompletion dataτ coords := by
    rw [mem_finiteConeBulkCompletion]
    intro β ν hν
    have hne : ν ≠ (0, ∅) := by
      intro h
      subst ν
      simpa using hν
    have hlevel : coneBulkCoefficient dataτ β ν
        (degreewiseCompletionCanonicalMap dataτ.quotData ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] (1 : BT))) =
        coneTensorCoefficient (R := ℂ) (S := laur.carrier) (M := M) dτ β ν
          ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] (1 : BT)) := by
      exact finiteConeBulkCoefficientCanonical dataτ β ν _
    rw [hlevel, coneTensorCoefficient_tmul]
    have hb : (((MvPolynomial.basisMonomials {a : Pos // Even (dτ a)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {a : Pos // Odd (dτ a)})).ExteriorAlgebra).repr
          (1 : BT) ν) = 0 := by
      let basis := (MvPolynomial.basisMonomials {a : Pos // Even (dτ a)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {a : Pos // Odd (dτ a)})).ExteriorAlgebra
      have hbase : basis (0, ∅) = 1 := by
        simp [basis, Module.Basis.tensorProduct_apply, MvPolynomial.basisMonomials,
          ExteriorAlgebra.basis_apply, ExteriorAlgebra.ιMulti_family]
        rfl
      change basis.repr (1 : BT) ν = 0
      rw [← hbase, Module.Basis.repr_self, Finsupp.single_apply]
      simp [Ne.symm hne]
    rw [hb, zero_smul]
  have hs : ∀ x : laur.carrier,
      laurentConeBulkScalar du laur M degM wt dτ dataτ x ∈ finiteConeBulkCompletion dataτ coords := by
    intro x
    rw [laurentConeBulkScalar_apply]
    exact hcanon x 1
  have hc : ∀ β : M,
      (laurentConeBulkGenerators du laur M degM wt dτ dataτ).2.2.1 β ∈
        finiteConeBulkCompletion dataτ coords := by
    intro β
    rw [laurentConeBulkGenerators_curve]
    exact hcanon 1 (AddMonoidAlgebra.single β 1)
  have hsupp : ∃ A : Subalgebra ℂ (coneBulkCompletedAlgebra dataτ),
      (A : Set (coneBulkCompletedAlgebra dataτ)) = finiteConeBulkCompletion dataτ coords := by
    have hadd : ∀ x ∈ finiteConeBulkCompletion dataτ coords,
        ∀ y ∈ finiteConeBulkCompletion dataτ coords,
          x + y ∈ finiteConeBulkCompletion dataτ coords := by
      intro x hx y hy
      rw [mem_finiteConeBulkCompletion] at hx hy ⊢
      intro β ν hν
      rw [map_add, hx β ν hν, hy β ν hν, add_zero]
    have hone : (1 : coneBulkCompletedAlgebra dataτ) ∈ finiteConeBulkCompletion dataτ coords := by
      have h1 := hs 1
      have heq : laurentConeBulkScalar du laur M degM wt dτ dataτ 1 = 1 := by
        rw [← heScalar]
        have honeT : (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) = (1 : T) := by
          rw [← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
        rw [honeT]
        exact e.map_one
      rw [heq] at h1
      exact h1
    have hsmul : ∀ (r : ℂ) (x : coneBulkCompletedAlgebra dataτ),
        x ∈ finiteConeBulkCompletion dataτ coords → r • x ∈ finiteConeBulkCompletion dataτ coords := by
      intro r x hx
      rw [mem_finiteConeBulkCompletion] at hx ⊢
      intro β ν hν
      rw [map_smul, hx β ν hν, smul_zero]
    refine ⟨{ carrier := finiteConeBulkCompletion dataτ coords
              add_mem' := fun hx hy => hadd _ hx _ hy
              mul_mem' := ?_
              algebraMap_mem' := ?_ }, rfl⟩
    · intro x y hx hy
      exact finiteConeBulkSupportMul dataτ coords x y hx hy
    · intro r
      rw [Algebra.algebraMap_eq_smul_one]
      exact hsmul r 1 hone
  obtain ⟨A, hA⟩ := hsupp
  have hle : Algebra.adjoin ℂ (scalars ∪ curves ∪ bulks) ≤ A.comap e := by
    apply Algebra.adjoin_le
    intro p hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨x, rfl⟩ := hp
      change e _ ∈ (A : Set (coneBulkCompletedAlgebra dataτ))
      rw [hA, heScalar]
      exact hs x
    · obtain ⟨β, rfl⟩ := hp
      change e _ ∈ (A : Set (coneBulkCompletedAlgebra dataτ))
      rw [hA, heCurve]
      exact hc β
    · obtain ⟨a, rfl⟩ := hp
      change e _ ∈ (A : Set (coneBulkCompletedAlgebra dataτ))
      rw [hA, heBulk]
      exact hmem a
  intro z hz
  obtain ⟨p, rfl⟩ := hz
  rw [← hA]
  apply hle
  rw [hgen]
  trivial

/-- Evaluate the polynomial generators with uniform control of the source ideals. -/
@[blueprint "finite_bulk_polynomial_evaluation"]
theorem finiteBulkPolynomialEvaluation
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (hpos : ∀ β, β ≠ 0 → 0 < wt β)
    (hfinite : ∀ B : ℝ, {β | wt β < B}.Finite)
    (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ))
    (P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ))
    (F : ℕ → Ideal (coneBulkCompletedAlgebra dataτ))
    (hG : IsActualConeBulkStructure dataτ AlgEquiv.refl G P F)
    (coords : Finset Pos) (y : Pos → coneBulkCompletedAlgebra dataτ)
    (hsupp : (Function.support y).Finite)
    (hdeg : ∀ a, y a ∈ G (2 - (d a : ℤ), (d a : ZMod 2)))
    (hzero : ∀ a, coneBulkCoefficient dataτ 0 (0, ∅) (y a) = 0)
    (hmem : ∀ a, y a ∈ finiteConeBulkCompletion dataτ coords),
    let E := {a : Pos // Even (d a)}
    let O := {a : Pos // Odd (d a)}
    let B := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
    let T := (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
    let sourceGenerators := laurentConeBulkGenerators du laur M degM wt d data
    let targetGenerators := laurentConeBulkGenerators du laur M degM wt dτ dataτ
    ∃ e : T →ₐ[ℂ] coneBulkCompletedAlgebra dataτ,
      (∀ x : laur.carrier, ∃ p : T,
        p = ((x ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) ∧
        laurentConeBulkScalar du laur M degM wt d data x =
          degreewiseCompletionCanonicalMap data.quotData p ∧
        e p = laurentConeBulkScalar du laur M degM wt dτ dataτ x) ∧
      (∀ β : M, ∃ p : T,
        p = (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) ∧
        sourceGenerators.2.2.1 β = degreewiseCompletionCanonicalMap data.quotData p ∧
        e p = targetGenerators.2.2.1 β) ∧
      (∀ a, ∃ p : T,
        p = (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) ∧
        sourceGenerators.2.2.2 a = degreewiseCompletionCanonicalMap data.quotData p ∧
        e p = y a) ∧
      (∀ w (p : data.grading w) u, u ≠ w →
        degreewiseCompletionComponent dataτ.quotData (e p.val) u = 0) ∧
      (∀ n, ∃ m, ∀ p ∈ data.J m, ConeBulkTruncationZero dataτ n (e p)) ∧
      Set.range e ⊆ finiteConeBulkCompletion dataτ coords := by
  letI := laur.commRing
  letI := laur.algebra
  intro G P F hG coords y hsupp hdeg hzero hmem
  let E := {a : Pos // Even (d a)}
  let O := {a : Pos // Odd (d a)}
  let B := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
  let T := (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
  have heval : ∃ e : T →ₐ[ℂ] coneBulkCompletedAlgebra dataτ,
      (∀ x : laur.carrier, e ((x ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) =
        laurentConeBulkScalar du laur M degM wt dτ dataτ x) ∧
      (∀ β : M, e (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) =
        (laurentConeBulkGenerators du laur M degM wt dτ dataτ).2.2.1 β) ∧
      (∀ a, e (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) = y a) := by
    obtain ⟨st, _, hactual, _⟩ :=
      actualConeBulkSuperGrading_exists dataτ (AlgEquiv.refl : coneBulkCompletedAlgebra dataτ ≃ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    have hG_eq : G = st.1 := by
      funext wp
      rcases wp with ⟨w, p⟩
      apply Submodule.ext
      intro x
      exact (((isActualConeBulkStructure_iff dataτ _ G P F).1 hG).1 w p x).trans
        ((((isActualConeBulkStructure_iff dataτ _ st.1 st.2.2.2.1 st.2.2.2.2.2).1 hactual).1 w p x).symm)
    have hy' : ∀ a, y a ∈ st.1 (2 - (d a : ℤ), (d a : ZMod 2)) := by
      intro a
      rw [← hG_eq]
      exact hdeg a
    have hyRing (a : Pos) : y a ∈ st.2.2.1.toSupercommutativeRing.grading
        (2 - (d a : ℤ), (d a : ZMod 2)) := by
      rw [← st.2.2.1.grading_eq_ringGrading]
      exact hy' a
    have hsuper (a b : Pos) : y a * y b =
        if (d a : ZMod 2) = 1 ∧ (d b : ZMod 2) = 1 then -(y b * y a) else y b * y a := by
      exact st.2.2.1.toSupercommutativeRing.supercomm (hyRing a) (hyRing b)
    have heven (a : E) (b : Pos) : Commute (y a.val) (y b) := by
      have ha : (d a.val : ZMod 2) = 0 := a.property.natCast_zmod_two
      simpa [Commute, SemiconjBy, ha] using hsuper a.val b
    have hodd (a b : O) : y a.val * y b.val = -(y b.val * y a.val) := by
      have ha : (d a.val : ZMod 2) = 1 := a.property.natCast_zmod_two
      have hb : (d b.val : ZMod 2) = 1 := b.property.natCast_zmod_two
      simpa [ha, hb] using hsuper a.val b.val
    have hoddSq (a : O) : y a.val * y a.val = 0 := by
      have hz : (2 : ℂ) • (y a.val * y a.val) = 0 := by
        simpa [show (2 : ℂ) = 1 + 1 by norm_num, add_smul] using
          (eq_neg_iff_add_eq_zero.mp (hodd a a))
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    let evenMap : (E →₀ ℂ) →ₗ[ℂ] coneBulkCompletedAlgebra dataτ :=
      Finsupp.linearCombination ℂ (fun a : E => y a.val)
    have hevenPair (v w : E →₀ ℂ) : Commute (evenMap v) (evenMap w) := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ => simpa only [map_add] using hv₁.add_left hv₂
      | single a c =>
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add w₁ w₂ hw₁ hw₂ => simpa only [map_add] using hw₁.add_right hw₂
        | single b t =>
          simpa only [evenMap, Finsupp.linearCombination_single] using
            ((heven a b.val).smul_left c).smul_right t
    let evenLift : MvPolynomial E ℂ →ₐ[ℂ] coneBulkCompletedAlgebra dataτ :=
      (SymmetricAlgebra.liftOfCommute ⟨evenMap, hevenPair⟩).comp
        (SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne :
          Module.Basis E ℂ (E →₀ ℂ))).symm.toAlgHom
    let oddMap : (O →₀ ℂ) →ₗ[ℂ] coneBulkCompletedAlgebra dataτ :=
      Finsupp.linearCombination ℂ (fun a : O => y a.val)
    have hoddPair (v w : O →₀ ℂ) : oddMap v * oddMap w = -(oddMap w * oddMap v) := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [map_add, add_mul, mul_add, neg_add]
        rw [hv₁, hv₂]
      | single a c =>
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add w₁ w₂ hw₁ hw₂ =>
          simp only [map_add, add_mul, mul_add, neg_add]
          rw [hw₁, hw₂]
        | single b t =>
          simp only [oddMap, Finsupp.linearCombination_single, smul_mul_assoc, mul_smul_comm,
            smul_neg, smul_smul]
          rw [hodd a b, smul_neg, mul_comm c t]
    have hoddMapSq (v : O →₀ ℂ) : oddMap v * oddMap v = 0 := by
      have hz : (2 : ℂ) • (oddMap v * oddMap v) = 0 := by
        simpa [show (2 : ℂ) = 1 + 1 by norm_num, add_smul] using
          (eq_neg_iff_add_eq_zero.mp (hoddPair v v))
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    let oddLift : ExteriorAlgebra ℂ (O →₀ ℂ) →ₐ[ℂ] coneBulkCompletedAlgebra dataτ :=
      ExteriorAlgebra.lift ℂ ⟨oddMap, hoddMapSq⟩
    have hevenLiftX (a : E) : evenLift (MvPolynomial.X a) = y a.val := by
      simp [evenLift, evenMap, Finsupp.coe_basisSingleOne]
    have hevenOddMap (a : E) (v : O →₀ ℂ) : Commute (y a.val) (oddMap v) := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => simpa only [map_add] using hv.add_right hw
      | single b c =>
        simpa only [oddMap, Finsupp.linearCombination_single] using (heven a b.val).smul_right c
    have hevenOddLift (a : E) (q : ExteriorAlgebra ℂ (O →₀ ℂ)) :
        Commute (y a.val) (oddLift q) := by
      induction q using ExteriorAlgebra.induction with
      | algebraMap c => simpa only [AlgHom.commutes] using Algebra.commute_algebraMap_right c (y a.val)
      | ι v => simpa only [oddLift, ExteriorAlgebra.lift_ι_apply] using hevenOddMap a v
      | mul x z hx hz => simpa only [map_mul] using hx.mul_right hz
      | add x z hx hz => simpa only [map_add] using hx.add_right hz
    have hevenOdd (p : MvPolynomial E ℂ) (q : ExteriorAlgebra ℂ (O →₀ ℂ)) :
        Commute (evenLift p) (oddLift q) := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        change Commute (evenLift (algebraMap ℂ (MvPolynomial E ℂ) c)) (oddLift q)
        rw [AlgHom.commutes]
        exact Algebra.commute_algebraMap_left c (oddLift q)
      | add x z hx hz => simpa only [map_add] using hx.add_left hz
      | mul_X p a hp => simpa only [map_mul, hevenLiftX] using hp.mul_left (hevenOddLift a q)
    let bulkLift : B →ₐ[ℂ] coneBulkCompletedAlgebra dataτ :=
      Algebra.TensorProduct.lift evenLift oddLift hevenOdd
    have hbulkImage (a : Pos) : bulkLift (natBulkGenerator ℂ d a) = y a := by
      rcases Nat.even_or_odd (d a) with ha | ha
      · rw [natBulkGenerator_of_even ℂ d a ha]
        change evenLift (MvPolynomial.X ⟨a, ha⟩) * oddLift 1 = y a
        simp [hevenLiftX]
      · rw [natBulkGenerator_of_odd ℂ d a ha]
        change evenLift 1 * oddLift (ExteriorAlgebra.ι ℂ (Finsupp.single ⟨a, ha⟩ 1)) = y a
        simp [oddLift, ExteriorAlgebra.lift_ι_apply, oddMap]
    let scalarLift : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) →ₐ[ℂ]
        coneBulkCompletedAlgebra dataτ :=
      (degreewiseCompletionCanonicalMap dataτ.quotData).comp Algebra.TensorProduct.includeLeft
    have hcentral (s : laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) (b : B) :
        Commute (scalarLift s) (bulkLift b) := by
      let BT := MvPolynomial {a : Pos // Even (dτ a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : Pos // Odd (dτ a)} →₀ ℂ)
      letI : Ring ((laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] BT) := Algebra.TensorProduct.instRing
      let iota : ((laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] BT) →ₐ[ℂ]
          coneBulkCompletedAlgebra dataτ := degreewiseCompletionCanonicalMap dataτ.quotData
      have hraw (p : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] BT) :
          Commute (s ⊗ₜ[ℂ] (1 : BT)) p := by
        induction p using TensorProduct.induction_on with
        | zero =>
          change (s ⊗ₜ[ℂ] (1 : BT)) * 0 = 0 * (s ⊗ₜ[ℂ] (1 : BT))
          simp
        | tmul x z =>
          change (s ⊗ₜ[ℂ] (1 : BT)) * (x ⊗ₜ[ℂ] z) =
            (x ⊗ₜ[ℂ] z) * (s ⊗ₜ[ℂ] (1 : BT))
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm s x]
        | add p q hp hq =>
          change (s ⊗ₜ[ℂ] (1 : BT)) * p = p * (s ⊗ₜ[ℂ] (1 : BT)) at hp
          change (s ⊗ₜ[ℂ] (1 : BT)) * q = q * (s ⊗ₜ[ℂ] (1 : BT)) at hq
          change (s ⊗ₜ[ℂ] (1 : BT)) * (p + q) = (p + q) * (s ⊗ₜ[ℂ] (1 : BT))
          rw [mul_add, add_mul, hp, hq]
      letI : TopologicalSpace (coneBulkCompletedAlgebra dataτ) := degreewiseCompletionTopology dataτ.quotData
      letI : T2Space (coneBulkCompletedAlgebra dataτ) := (degreewiseCompletionDenseRange dataτ.quotData).1
      have hdense : DenseRange iota := (degreewiseCompletionDenseRange dataτ.quotData).2
      have hcont := degreewiseCompletionSeparatelyContinuousMul dataτ.quotData
      have heq : (fun x => scalarLift s * x) = (fun x => x * scalarLift s) := by
        apply hdense.equalizer (hcont.1 (scalarLift s)) (hcont.2 (scalarLift s))
        funext p
        change iota (s ⊗ₜ[ℂ] (1 : BT)) * iota p = iota p * iota (s ⊗ₜ[ℂ] (1 : BT))
        rw [← map_mul, ← map_mul, (hraw p).eq]
      exact congrFun heq (bulkLift b)
    let e : T →ₐ[ℂ] coneBulkCompletedAlgebra dataτ :=
      Algebra.TensorProduct.lift scalarLift bulkLift hcentral
    refine ⟨e, ?_, ?_, ?_⟩
    · intro x
      change scalarLift (x ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) * bulkLift 1 = _
      simpa [scalarLift, Algebra.TensorProduct.includeLeft_apply] using
        (laurentConeBulkScalar_apply du laur M degM wt dτ dataτ x).symm
    · intro β
      change scalarLift ((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) * bulkLift 1 = _
      simpa [scalarLift, Algebra.TensorProduct.includeLeft_apply] using
        (laurentConeBulkGenerators_curve du laur M degM wt dτ dataτ β).symm
    · intro a
      change scalarLift ((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) *
        bulkLift (natBulkGenerator ℂ d a) = y a
      rw [← Algebra.TensorProduct.one_def, map_one, one_mul, hbulkImage]
  obtain ⟨e, heScalar, heCurve, heBulk⟩ := heval
  have hgraded : ∀ w (p : data.grading w) u, u ≠ w →
      degreewiseCompletionComponent dataτ.quotData (e p.val) u = 0 := by
    let E := {a : Pos // Even (d a)}
    let O := {a : Pos // Odd (d a)}
    let B := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
    let T := (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
    let I := (Σ w : ℤ, laur.grading w) ⊕ M ⊕ Pos
    let gen : I → T := fun i => match i with
      | .inl x => ((x.2.val ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B))
      | .inr (.inl β) => (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B))
      | .inr (.inr a) => (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)
    let deg : I → ℤ := fun i => match i with
      | .inl x => x.1
      | .inr (.inl β) => degM β
      | .inr (.inr a) => 2 - (d a : ℤ)
    letI : Ring T := Algebra.TensorProduct.instRing
    letI : GradedAlgebra (R := ℂ) (A := T) data.grading := {
      toDecomposition := data.quotData.internal.chooseDecomposition
      one_mem := data.quotData.one_mem
      mul_mem := fun {u v} _ _ hx hy => data.hmul u v ⟨_, hx⟩ ⟨_, hy⟩ }
    letI : ∀ w : ℤ, AddCommGroup ↥((dataτ.quotData.quotientTower w).lim) :=
      fun _ => Module.addCommMonoidToAddCommGroup ℂ
    letI : DirectSum.GRing (fun w : ℤ => ↥((dataτ.quotData.quotientTower w).lim)) :=
      dataτ.quotData.sequenceGRing
    letI : DirectSum.GAlgebra ℂ (fun w : ℤ => ↥((dataτ.quotData.quotientTower w).lim)) :=
      dataτ.quotData.sequenceGAlgebra
    let target : ℤ → Submodule ℂ (coneBulkCompletedAlgebra dataτ) :=
      DirectSum.summand ℂ (fun w : ℤ => ↥((dataτ.quotData.quotientTower w).lim))
    letI : SetLike.GradedMonoid target := inferInstanceAs
      (SetLike.GradedMonoid (DirectSum.summand ℂ (fun w : ℤ => ↥((dataτ.quotData.quotientTower w).lim))))
    have hraw (d' : Pos → ℕ)
        (q : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
          laur.grading M _ degM wt d') (w v : ℤ) (x : laur.carrier)
        (m : AddMonoidAlgebra ℂ M) (hx : x ∈ laur.grading w)
        (hm : m ∈ AddMonoidAlgebra.gradeBy ℂ degM v) :
        ((x ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] (1 : MvPolynomial {a : Pos // Even (d' a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : Pos // Odd (d' a)} →₀ ℂ))) ∈ q.grading (w + v) := by
      obtain ⟨hS, hq⟩ := q.grading_eq
      let GS : TauCeti.InternalGrading ℂ laur.carrier ℤ := ⟨laur.grading, hS⟩
      let GM : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ M) ℤ :=
        ⟨AddMonoidAlgebra.gradeBy ℂ degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
      let GB : TauCeti.InternalGrading ℂ (MvPolynomial {a : Pos // Even (d' a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : Pos // Odd (d' a)} →₀ ℂ)) ℤ :=
        ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d' (w, p),
          (superPolyBulkFiltration ℂ d').2.1⟩
      have hunit : (1 : MvPolynomial {a : Pos // Even (d' a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : Pos // Odd (d' a)} →₀ ℂ)) ∈ GB.piece 0 :=
        (superPolyBulkFiltration ℂ d').2.2.1
      rw [hq]
      simpa only [add_zero] using
        ((GS.tensorProduct GM).tmul_mem_tensorProduct GB
          (GS.tmul_mem_tensorProduct GM hx hm) hunit)
    have honeM : (1 : AddMonoidAlgebra ℂ M) ∈ AddMonoidAlgebra.gradeBy ℂ degM 0 := by
      simpa only [AddMonoidAlgebra.one_def, map_zero] using
        (AddMonoidAlgebra.single_mem_gradeBy degM (0 : M) (1 : ℂ))
    have hscalar (d' : Pos → ℕ)
        (q : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
          laur.grading M _ degM wt d') (w : ℤ) (x : laur.carrier) (hx : x ∈ laur.grading w) :
        ((x ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ]
          (1 : MvPolynomial {a : Pos // Even (d' a)} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({a : Pos // Odd (d' a)} →₀ ℂ))) ∈ q.grading w := by
      simpa only [add_zero] using hraw d' q w 0 x 1 hx honeM
    have hcurve (d' : Pos → ℕ)
        (q : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
          laur.grading M _ degM wt d') (β : M) :
        (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ]
          (1 : MvPolynomial {a : Pos // Even (d' a)} ℂ ⊗[ℂ]
            ExteriorAlgebra ℂ ({a : Pos // Odd (d' a)} →₀ ℂ))) ∈ q.grading (degM β) := by
      simpa only [zero_add] using hraw d' q 0 (degM β) 1 _ laur.presentation.one_mem
        (AddMonoidAlgebra.single_mem_gradeBy degM β (1 : ℂ))
    have hgen : Algebra.adjoin ℂ (Set.range gen) = ⊤ := by
      let S : Subalgebra ℂ T := Algebra.adjoin ℂ (Set.range gen)
      let P := (Polynomial ℂ ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] B
      let f : P →ₐ[ℂ] T := Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
          (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)
      have hraw : ∀ p : P, f p ∈ S := by
        have hle : Algebra.adjoin ℂ (coneBulkRawPolynomialGenerators ℂ M d) ≤ S.comap f := by
          apply Algebra.adjoin_le
          intro p hp
          rcases (coneBulkRawPolynomialGenerators_mem ℂ M d).1 hp with (hp | ⟨β, hp⟩) | ⟨a, hp⟩
          · subst p
            change f _ ∈ S
            have hf : f ((Polynomial.X ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) = 0 := by
              change (Algebra.TensorProduct.map
                (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
                  (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)) _ = 0
              simp only [Algebra.TensorProduct.map_tmul, Polynomial.aeval_X, AlgHom.id_apply,
                TensorProduct.zero_tmul]
            rw [hf]
            exact S.zero_mem
          · subst p
            change f _ ∈ S
            have hf : f (((1 : Polynomial ℂ) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) =
                (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) := by
              change (Algebra.TensorProduct.map
                (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
                  (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)) _ = _
              simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
            rw [hf]
            apply Algebra.subset_adjoin
            exact ⟨Sum.inr (Sum.inl β), rfl⟩
          · subst p
            change f _ ∈ S
            have hf : f (((1 : Polynomial ℂ) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) =
                (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) := by
              change (Algebra.TensorProduct.map
                (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
                  (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B)) _ = _
              simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
            rw [hf]
            apply Algebra.subset_adjoin
            exact ⟨Sum.inr (Sum.inr a), rfl⟩
        intro p
        apply hle
        rw [coneBulkPolynomialGeneratorsAdjoin ℂ M d]
        trivial
      rw [eq_top_iff]
      intro p hp
      clear hp
      change p ∈ S
      induction p using TensorProduct.inductionOn with
      | tmul sm b =>
        induction sm using TensorProduct.inductionOn with
        | tmul s m =>
          have hs : ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) ∈ S := by
            letI : DirectSum.Decomposition laur.grading := laur.presentation.isInternal.chooseDecomposition
            have hsum := DirectSum.sum_support_decompose laur.grading s
            have hfac : ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) =
                ∑ w ∈ (DirectSum.decompose laur.grading s).support,
                  (((DirectSum.decompose laur.grading s w : laur.carrier) ⊗ₜ[ℂ]
                    (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) := by
              conv_lhs => rw [← hsum]
              simp only [TensorProduct.sum_tmul]
            rw [hfac]
            apply S.sum_mem
            intro w hw
            apply Algebra.subset_adjoin
            exact ⟨Sum.inl ⟨w, DirectSum.decompose laur.grading s w⟩, rfl⟩
          have hm : ((1 : laur.carrier) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b ∈ S := by
            have hm' := hraw (((1 : Polynomial ℂ) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)
            change (Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (Polynomial.aeval (0 : laur.carrier))
                (AlgHom.id ℂ (AddMonoidAlgebra ℂ M))) (AlgHom.id ℂ B))
              (((1 : Polynomial ℂ) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ S at hm'
            simpa only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] using hm' 
          have hfac : ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) =
              ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B)) *
              (((1 : laur.carrier) ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) := by
            simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hfac]
          exact S.mul_mem hs hm
        | add x y hx hy =>
          simp only [TensorProduct.add_tmul]
          exact S.add_mem hx hy
      | add x y hx hy => exact S.add_mem hx hy
    have hsource : ∀ i, gen i ∈ data.grading (deg i) := by
      intro i
      rcases i with ⟨w, x⟩ | β | a
      · exact hscalar d data w x.val x.property
      · exact hcurve d data β
      · exact (coneBulkCompletion_parity_split data).2 a |>.1
    have hcanonical (w : ℤ) (p : dataτ.grading w) :
        degreewiseCompletionCanonicalMap dataτ.quotData p.val ∈ target w := by
      rw [degreewiseCompletionCanonicalMap_of_mem dataτ.quotData w p]
      exact DirectSum.of_mem_summand w _
    have hy (a : Pos) : y a ∈ target (2 - (d a : ℤ)) := by
      apply (mem_degreewiseCompletionDegreePiece_iff dataτ.quotData _ _).2
      exact ((((isActualConeBulkStructure_iff dataτ _ G P F).1 hG).1
        (2 - (d a : ℤ)) (d a : ZMod 2) (y a)).1 (hdeg a)).1
    have himage : ∀ i, e (gen i) ∈ target (deg i) := by
      intro i
      rcases i with ⟨w, x⟩ | β | a
      · change e (((x.val ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] (1 : B))) ∈ target w
        rw [heScalar, laurentConeBulkScalar_apply]
        exact hcanonical w ⟨_, hscalar dτ dataτ w x.val x.property⟩
      · change e ((((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B))) ∈ target (degM β)
        rw [heCurve, laurentConeBulkGenerators_curve]
        exact hcanonical (degM β) ⟨_, hcurve dτ dataτ β⟩
      · change e ((((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)) ∈ target (2 - (d a : ℤ))
        rw [heBulk]
        exact hy a
    intro w p u hu
    have hp : e p.val ∈ target w :=
      AlgHom.map_mem_of_adjoin_range_eq_top (e := gen) (deg := deg) e hgen hsource himage p.property
    exact (mem_degreewiseCompletionDegreePiece_iff dataτ.quotData w _).1 hp u hu
  have hfiltered : ∀ n, ∃ m, ∀ p ∈ data.J m,
      ConeBulkTruncationZero dataτ n (e p) := by
    have hpow : ∀ n (x : coneBulkCompletedAlgebra dataτ),
        coneBulkCoefficient dataτ 0 (0, ∅) x = 0 →
        ∃ k : ℕ, ConeBulkTruncationZero dataτ n (x ^ k) := by
      intro n x hx
      exact finiteBulkEvaluationFiltration du laur M degM wt dτ dataτ hpos hfinite x hx n
    obtain ⟨st, _, hactual, _⟩ :=
      actualConeBulkSuperGrading_exists dataτ
        (AlgEquiv.refl : coneBulkCompletedAlgebra dataτ ≃ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    have hfil (n : ℕ) (x : coneBulkCompletedAlgebra dataτ) :
        x ∈ st.2.2.2.2.2 n ↔ ConeBulkTruncationZero dataτ n x := by
      have h := isActualConeBulkStructure_filtration_iff dataτ
        (AlgEquiv.refl : coneBulkCompletedAlgebra dataτ ≃ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
        st.1 st.2.2.2.1 st.2.2.2.2.2 hactual n x
      simp only [AlgEquiv.coe_refl, id_eq] at h
      constructor
      · intro hx
        exact coneBulkTruncationZero_of_components dataτ n x (h.mp hx)
      · intro hx
        exact h.mpr (coneBulkTruncationZero_component dataτ n x hx)
    have huniform (n : ℕ) : ∃ k : ℕ, 0 < k ∧
        ∀ a, ConeBulkTruncationZero dataτ n (y a ^ k) := by
      choose k hk using fun a => hpow n (y a) (hzero a)
      obtain ⟨K, hK⟩ := (hsupp.image k).exists_le
      refine ⟨K + 1, Nat.zero_lt_succ K, ?_⟩
      intro a
      by_cases ha : a ∈ Function.support y
      · have hle : k a ≤ K + 1 := Nat.le_succ_of_le (hK (k a) ⟨a, ha, rfl⟩)
        apply (hfil n _).mp
        have hmem : y a ^ k a ∈ st.2.2.2.2.2 n := (hfil n _).mpr (hk a)
        have hsum : K + 1 - k a + k a = K + 1 := Nat.sub_add_cancel hle
        rw [← hsum, pow_add]
        exact (st.2.2.2.2.2 n).mul_mem_left _ hmem
      · have hy : y a = 0 := by simpa only [Function.mem_support, not_not] using ha
        rw [hy, zero_pow (Nat.succ_ne_zero K)]
        exact (hfil n _).mp (st.2.2.2.2.2 n).zero_mem
    have hcontrol : ∀ n, ∃ m, ∀ p ∈ data.J m,
        ConeBulkTruncationZero dataτ n (e p) := by
      intro n
      obtain ⟨k, hkpos, hky⟩ := huniform n
      obtain ⟨A, hA⟩ := (hsupp.image (fun a : Pos => a.val)).exists_le
      let m := max n (max A k)
      let E := {a : Pos // Even (d a)}
      let O := {a : Pos // Odd (d a)}
      let B := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
      let SM := laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M
      let g : B →ₐ[ℂ] coneBulkCompletedAlgebra dataτ := e.comp
        (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] SM ⊗[ℂ] B)
      have hg (a : Pos) : g (natBulkGenerator ℂ d a) = y a := by
        change e ((1 : SM) ⊗ₜ[ℂ] natBulkGenerator ℂ d a) = y a
        rw [Algebra.TensorProduct.one_def]
        exact heBulk a
      have hb : ∀ b ∈ (superPolyBulkFiltration ℂ d).1 m,
          g b ∈ st.2.2.2.2.2 n := by
        have hle : (superPolyBulkFiltration ℂ d).1 m ≤
            Ideal.comap g (st.2.2.2.2.2 n) := by
          rw [superPolyBulkFiltration_ideal_span]
          apply Ideal.span_le.mpr
          rintro _ ⟨a, rfl⟩
          change g (if (a : ℕ) ≤ m + 1 then natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩ ^ (m + 1)
            else natBulkGenerator ℂ d ⟨(a : ℕ), a.2⟩) ∈ st.2.2.2.2.2 n
          by_cases ha : (a : ℕ) ≤ m + 1
          · simp only [ha, ↓reduceIte, map_pow]
            rw [hg ⟨(a : ℕ), a.2⟩]
            have hkm : k ≤ m + 1 := by dsimp [m]; omega
            have hsum : m + 1 - k + k = m + 1 := Nat.sub_add_cancel hkm
            rw [← hsum, pow_add]
            exact (st.2.2.2.2.2 n).mul_mem_left _ ((hfil n _).mpr (hky ⟨(a : ℕ), a.2⟩))
          · simp only [ha, ↓reduceIte]
            rw [hg ⟨(a : ℕ), a.2⟩]
            have hy : y ⟨(a : ℕ), a.2⟩ = 0 := by
              by_contra hne
              have hs : (⟨(a : ℕ), a.2⟩ : Pos) ∈ Function.support y := Function.mem_support.mpr hne
              have hbound := hA (a : ℕ) ⟨⟨(a : ℕ), a.2⟩, hs, rfl⟩
              dsimp [m] at ha
              omega
            rw [hy]
            exact (st.2.2.2.2.2 n).zero_mem
        intro b hb
        exact (Ideal.mem_comap).mp (hle hb)
      have hcurve (β : M) (hβ : ((m + 1 : ℕ) : ℝ) ≤ wt β) :
          e (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ]
            (1 : B)) ∈ st.2.2.2.2.2 n := by
        apply (hfil n _).mpr
        rw [heCurve β, laurentConeBulkGenerators_curve]
        apply coneBulkCurveTruncation dataτ n β
        have hnm : n ≤ m := le_max_left n (max A k)
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hnm
        exact le_trans hcast hβ
      refine ⟨m, ?_⟩
      intro p hp
      apply (hfil n _).mp
      have hmap : (data.J m).restrictScalars ℂ ≤
          ((st.2.2.2.2.2 n).restrictScalars ℂ).comap e.toLinearMap := by
        rw [data.J_eq m]
        apply Submodule.span_le.mpr
        rintro _ ⟨s, c, b, rfl, hc | hc⟩
        · change e ((s ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] b) ∈ st.2.2.2.2.2 n
          change c ∈ AddMonoidAlgebra.supported ℂ ℂ
            {β : M | ((m + 1 : ℕ) : ℝ) ≤ wt β} at hc
          rw [AddMonoidAlgebra.supported_eq_span_single] at hc
          induction hc using Submodule.span_induction with
          | mem c hc =>
            obtain ⟨β, hβ, rfl⟩ := hc
            change e ((s ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] b) ∈ st.2.2.2.2.2 n
            have hfac : ((s ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] b) =
                ((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] b) *
                (((1 : laur.carrier) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] (1 : B)) := by
              simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
            rw [hfac, map_mul]
            exact (st.2.2.2.2.2 n).mul_mem_left _ (hcurve β hβ)
          | zero => simp
          | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
            exact (st.2.2.2.2.2 n).add_mem ih₁ ih₂
          | smul r c hc ih =>
            simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul]
            exact ((st.2.2.2.2.2 n).restrictScalars ℂ).smul_mem r ih
        · change e ((s ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] b) ∈ st.2.2.2.2.2 n
          have hfac : ((s ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] b) =
              ((s ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (1 : B)) * ((1 : SM) ⊗ₜ[ℂ] b) := by
            simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hfac, map_mul]
          exact (st.2.2.2.2.2 n).mul_mem_left _ (hb b hc)
      exact hmap hp
    exact hcontrol
  have hrange := finiteBulkEvaluationSupport du laur M degM wt d dτ data dataτ
    coords y hmem e heScalar heCurve heBulk
  refine ⟨e, ?_, ?_, ?_, hgraded, hfiltered, hrange⟩
  · intro x
    exact ⟨_, rfl, laurentConeBulkScalar_apply du laur M degM wt d data x, heScalar x⟩
  · intro β
    exact ⟨_, rfl, laurentConeBulkGenerators_curve du laur M degM wt d data β, heCurve β⟩
  · intro a
    exact ⟨_, rfl, laurentConeBulkGenerators_bulk du laur M degM wt d data a, heBulk a⟩

end HodgeAtoms
