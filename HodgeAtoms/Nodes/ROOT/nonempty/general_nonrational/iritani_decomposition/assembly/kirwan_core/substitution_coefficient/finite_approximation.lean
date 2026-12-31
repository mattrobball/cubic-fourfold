module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.completion_component_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.Data.Multiset.Sort

/-!
Approximation of an element of the completed cone-bulk ring by a finite sum of scalar times curve
monomial times bulk word.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "Raw[" S "," M "," d "]" =>
  ((S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
local notation "Scal[" data "," s "]" =>
  degreewiseCompletionCanonicalMap (data).quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)
local notation "Curve[" data "," β "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1)
local notation "Bulk[" data "," d "," a "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)
local notation "Word[" b "," ν "]" =>
  (List.map (fun a => b (Subtype.val a) ^ (Prod.fst ν) a) (Finset.sort (Prod.fst ν).support)).prod *
    (List.map (fun a => b (Subtype.val a)) (Finset.sort (Prod.snd ν))).prod

/-- Every element `x` of the completed cone-bulk ring agrees, to any given precision `N`, with a finite
sum of products (scalar) * (curve monomial) * (word in the bulk variables); the scalars in the terms of
level at most `N'` are the coefficients of `x`. -/
theorem coneBulk_exists_finite_approximation
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (x : coneBulkCompletedAlgebra data) (N N' : ℕ) :
    ∃ s : (M × Idx[d]) →₀ S,
      ConeBulkTruncationZero data N (x - s.sum fun t c =>
        Scal[data,c] * Curve[data,t.1] * Word[(fun a => Bulk[data,d,a]),t.2]) ∧
      ∀ β ν, coneBulkCoefficientLevel wt β ν ≤ N' → s (β, ν) = coneBulkCoefficient data β ν x := by
  classical
  letI : Ring (NatBulkSuperPolynomialAlgebra ℂ d) := Algebra.TensorProduct.instRing
  letI : Ring (S ⊗[ℂ] AddMonoidAlgebra ℂ M) := Algebra.TensorProduct.instRing
  letI : Ring (Raw[S,M,d]) := Algebra.TensorProduct.instRing
  let canon := degreewiseCompletionCanonicalMap data.quotData
  let L : ℕ := max N N'
  let K : ∀ w : ℤ, ℕ → Submodule ℂ (data.grading w) :=
    fun w n => ((data.J n).restrictScalars ℂ).comap (data.grading w).subtype
  let Sx := (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from x).support
  have hzero : ∀ w : ℤ, w ∉ Sx → degreewiseCompletionComponent data.quotData x w = 0 := by
    intro w hw
    change (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from x) w = 0
    exact DFinsupp.notMem_support_iff.mp hw
  choose r0 hr0 using fun i : ℤ =>
    degreewiseCompletion_exists_rep data.quotData L i (degreewiseCompletionComponent data.quotData x i)
  let r : ∀ i : ℤ, data.grading i := fun i => if i ∈ Sx then r0 i else 0
  have hr_obj : ∀ w : ℤ,
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (data.quotData.kernel_antitone w) L
        ((degreewiseCompletionComponent data.quotData x w).val L) =
      Submodule.Quotient.mk (r w) := by
    intro w
    by_cases hw : w ∈ Sx
    · have hrw : r w = r0 w := by simp [r, hw]
      rw [hrw]
      exact hr0 w
    · have hzw := hzero w hw
      have hrw : r w = 0 := by simp [r, hw]
      rw [hrw, hzw]
      exact (TauCeti.ModuleTower.quotientsObjEquiv (K w)
        (data.quotData.kernel_antitone w) L).map_zero
  let q : Raw[S,M,d] := ∑ i ∈ Sx, (r i : Raw[S,M,d])
  have hcomp_zero : ∀ w : ℤ,
      degreewiseCompletionComponent data.quotData (0 : coneBulkCompletedAlgebra data) w = 0 := by
    intro w
    change (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from
      (0 : coneBulkCompletedAlgebra data)) w = 0
    exact DirectSum.zero_apply w
  have hcomp_zero_ne : ∀ {i w : ℤ} (g : data.grading i), i ≠ w →
      degreewiseCompletionComponent data.quotData (canon (g : Raw[S,M,d])) w = 0 := by
    intro i w g hne
    let z : ↥((data.quotData.quotientTower i).lim) :=
      TauCeti.ModuleTower.toLimQuotients (K i) (data.quotData.kernel_antitone i) g
    have hcanon : (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from
        canon (g : Raw[S,M,d])) =
        DirectSum.of (fun j => ↥((data.quotData.quotientTower j).lim)) i z := by
      exact degreewiseCompletionCanonicalMap_of_mem data.quotData i g
    change (show ⨁ j : ℤ, ↥((data.quotData.quotientTower j).lim) from
      canon (g : Raw[S,M,d])) w = 0
    rw [hcanon]
    rw [DirectSum.of_apply]
    simp [hne]
  have hsum_comp : ∀ (Tset : Finset ℤ) (w : ℤ),
      degreewiseCompletionComponent data.quotData
        (canon (∑ i ∈ Tset, (r i : Raw[S,M,d]))) w =
      ∑ i ∈ Tset, degreewiseCompletionComponent data.quotData
        (canon (r i : Raw[S,M,d])) w := by
    intro Tset w
    induction Tset using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        have hc0 : canon (0 : Raw[S,M,d]) = 0 := map_zero canon
        rw [hc0, hcomp_zero w]
        rfl
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_add, degreewiseCompletionComponent_add data.quotData,
          ih, Finset.sum_insert ha]
  have hcomp_q_w : ∀ w : ℤ,
      degreewiseCompletionComponent data.quotData (canon q) w =
        if w ∈ Sx then
          degreewiseCompletionComponent data.quotData (canon (r w : Raw[S,M,d])) w
        else 0 := by
    intro w
    change degreewiseCompletionComponent data.quotData
      (canon (∑ i ∈ Sx, (r i : Raw[S,M,d]))) w = _
    rw [hsum_comp Sx w]
    by_cases hw : w ∈ Sx
    · rw [if_pos hw]
      rw [Finset.sum_eq_single_of_mem (s := Sx) w hw]
      · intro i hi hne
        exact hcomp_zero_ne (r i) hne
    · rw [if_neg hw]
      apply Finset.sum_eq_zero
      intro i hi
      exact hcomp_zero_ne (r i) (fun h => hw (h ▸ hi))
  have hlim_q : ∀ w : ℤ,
      (data.quotData.quotientTower w).limπ L
        (degreewiseCompletionComponent data.quotData (canon q) w) =
      if w ∈ Sx then
        (data.quotData.quotientTower w).limπ L
          (degreewiseCompletionComponent data.quotData (canon (r w : Raw[S,M,d])) w)
      else 0 := by
    intro w
    rw [hcomp_q_w w]
    split_ifs <;> simp
  have hr_lim : ∀ w : ℤ,
      (data.quotData.quotientTowerLimEquiv w
        (degreewiseCompletionComponent data.quotData x w)).1 L =
      Submodule.Quotient.mk (r w) := by
    intro w
    rw [QuotientComponentProductData.quotientTowerLimEquiv_apply]
    exact hr_obj w
  have hZ_L : ConeBulkTruncationZero data L (x - canon q) := by
    refine coneBulkTruncationZero_of_components data L (x - canon q) fun w => ?_
    have hlr := limπ_eq_limπ_canonicalMap_of_quotientTowerLimEquiv data.quotData w
      (degreewiseCompletionComponent data.quotData x w) (r w) L (hr_lim w)
    rw [degreewiseCompletionComponent_sub data.quotData]
    rw [map_sub]
    rw [hlim_q w]
    by_cases hw : w ∈ Sx
    · rw [if_pos hw, hlr, sub_self]
    · rw [if_neg hw]
      have hrw : r w = 0 := by
        dsimp [r]
        simp [hw]
      have hrwP : (r w : Raw[S,M,d]) = 0 := congrArg Subtype.val hrw
      have hBzero : (data.quotData.quotientTower w).limπ L
          (degreewiseCompletionComponent data.quotData
            (canon (r w : Raw[S,M,d])) w) = 0 := by
        have hczero : canon (r w : Raw[S,M,d]) = 0 := by
          rw [hrwP, map_zero]
        rw [hczero, hcomp_zero w]
        simp
      rw [hlr, hBzero, sub_zero]
  have hZ_N : ConeBulkTruncationZero data N (x - canon q) := by
    refine coneBulkTruncationZero_of_components data N (x - canon q) fun w => ?_
    have hℓ : N ≤ L := le_max_left _ _
    have hb : degreewiseCompletionComponent data.quotData (x - canon q) w ∈
        LinearMap.ker ((data.quotData.quotientTower w).limπ L) :=
      coneBulkTruncationZero_component data L (x - canon q) hZ_L w
    have hb' := (data.quotData.quotientTower w).ker_limπ_antitone hℓ hb
    exact LinearMap.mem_ker.mp hb'
  have hq_coeff : ∀ (β : M) (ν : Idx[d]),
      coneBulkCoefficientLevel wt β ν ≤ L →
      coneTensorCoefficient (R := ℂ) (S := S) d β ν q =
        coneBulkCoefficient data β ν x := by
    intro β ν hν
    rw [coneBulkCoefficient_eq_levelLift]
    exact (degreewiseCompletionLevelLift_eq_sum_rep data.quotData x r hr_obj hν
      (coneTensorCoefficient (R := ℂ) (S := S) d β ν)
      (coneTensorCoefficient_eq_zero_of_mem data β ν)).symm
  let Bbulk : Module.Basis (Idx[d]) ℂ (NatBulkSuperPolynomialAlgebra ℂ d) :=
    (MvPolynomial.basisMonomials (EvenIdx[d]) ℂ).tensorProduct
      ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
  let eCurve : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ≃ₗ[ℂ] (M →₀ S) :=
    TensorProduct.equivFinsuppOfBasisRight (AddMonoidAlgebra.basis M ℂ)
  let eBulk : Raw[S,M,d] ≃ₗ[ℂ]
      (Idx[d] →₀ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) :=
    TensorProduct.equivFinsuppOfBasisRight Bbulk
  let eMapRange : (Idx[d] →₀ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) ≃ₗ[ℂ]
      (Idx[d] →₀ (M →₀ S)) :=
    Finsupp.mapRange.linearEquiv eCurve
  let eProd : (Idx[d] →₀ (M →₀ S)) ≃ₗ[ℂ] ((Idx[d] × M) →₀ S) :=
    (Finsupp.curryLinearEquiv ℂ).symm
  let eSwap : ((Idx[d] × M) →₀ S) ≃ₗ[ℂ] ((M × Idx[d]) →₀ S) :=
    Finsupp.domLCongr (Equiv.prodComm M Idx[d]).symm
  let eExpand : Raw[S,M,d] ≃ₗ[ℂ] ((M × Idx[d]) →₀ S) :=
    ((eBulk.trans eMapRange).trans eProd).trans eSwap
  let rawf : (M × Idx[d]) → S → Raw[S,M,d] := fun t c =>
    (c ⊗ₜ[ℂ] AddMonoidAlgebra.single t.1 (1 : ℂ)) ⊗ₜ[ℂ] Bbulk t.2
  let s : (M × Idx[d]) →₀ S := eExpand q
  have hExpand_symm : ∀ s' : (M × Idx[d]) →₀ S,
      eExpand.symm s' = s'.sum rawf := by
    intro s'
    induction s' using Finsupp.induction_linear with
    | zero => simp [rawf]
    | add s1 s2 ih1 ih2 =>
        rw [map_add, ih1, ih2, Finsupp.sum_add_index']
        · intro t
          simp [rawf]
        · intro t c1 c2
          simp [rawf, TensorProduct.add_tmul]
    | single t c =>
        rw [Finsupp.sum_single_index (by simp [rawf])]
        obtain ⟨β, ν⟩ := t
        have h1 : eSwap.symm (Finsupp.single (β, ν) c) =
            Finsupp.single (ν, β) c := by
          simp [eSwap, Finsupp.domLCongr_single]
        have h2 : eProd.symm (Finsupp.single (ν, β) c) =
            Finsupp.single ν (Finsupp.single β c) := by
          change Finsupp.curry (Finsupp.single (ν, β) c) = _
          exact Finsupp.curry_single (ν, β) c
        have h3 : eMapRange.symm (Finsupp.single ν (Finsupp.single β c)) =
            Finsupp.single ν (c ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) := by
          dsimp [eMapRange]
          rw [Finsupp.mapRange.linearEquiv_symm, Finsupp.mapRange.linearEquiv_apply,
            Finsupp.mapRange_single]
          congr 1
          dsimp [eCurve]
          rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,
            Finsupp.sum_single_index (by simp), AddMonoidAlgebra.basis_apply]
        have h4 : eBulk.symm
            (Finsupp.single ν (c ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ))) =
            (c ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] Bbulk ν := by
          dsimp [eBulk]
          rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,
            Finsupp.sum_single_index (by simp)]
        have hstep : eExpand.symm (Finsupp.single (β, ν) c) =
            eBulk.symm (eMapRange.symm (eProd.symm (eSwap.symm
              (Finsupp.single (β, ν) c)))) := by
          simp only [eExpand, LinearEquiv.symm_trans_apply]
        rw [hstep, h1, h2, h3, h4]
  have hq_expand : q = s.sum rawf := by
    rw [← hExpand_symm s]
    exact (eExpand.symm_apply_apply q).symm
  have hcoef_summand : ∀ (t : M × Idx[d]) (c : S) (β : M) (ν : Idx[d]),
      coneTensorCoefficient (R := ℂ) (S := S) d β ν (rawf t c) =
        if t = (β, ν) then c else 0 := by
    intro t c β ν
    obtain ⟨β0, ν0⟩ := t
    dsimp [rawf]
    rw [coneTensorCoefficient_tmul]
    change (Bbulk.repr (Bbulk ν0) ν) •
        ((AddMonoidAlgebra.single β0 (1 : ℂ)).coeff β • c) =
      if (β0, ν0) = (β, ν) then c else 0
    rw [Module.Basis.repr_self]
    by_cases hβ : β0 = β <;> by_cases hν : ν0 = ν <;>
      simp [hβ, hν, Finsupp.single_apply, AddMonoidAlgebra.coeff_single_apply]
  have hcoef_expand : ∀ (s' : (M × Idx[d]) →₀ S) (β : M) (ν : Idx[d]),
      coneTensorCoefficient (R := ℂ) (S := S) d β ν (s'.sum rawf) = s' (β, ν) := by
    intro s' β ν
    induction s' using Finsupp.induction_linear with
    | zero => simp [rawf]
    | add s1 s2 ih1 ih2 =>
        have hsum : (s1 + s2).sum rawf = s1.sum rawf + s2.sum rawf := by
          rw [Finsupp.sum_add_index']
          · intro t
            simp [rawf]
          · intro t c1 c2
            simp [rawf, TensorProduct.add_tmul]
        rw [hsum, map_add, ih1, ih2, Finsupp.add_apply]
    | single t c =>
        rw [Finsupp.sum_single_index (by simp [rawf]), hcoef_summand t c β ν]
        by_cases h : t = (β, ν)
        · subst h
          simp
        · have h' : (β, ν) ≠ t := Ne.symm h
          simp [h, h']
  have hcoef_s : ∀ (β : M) (ν : Idx[d]),
      s (β, ν) = coneTensorCoefficient (R := ℂ) (S := S) d β ν q := by
    intro β ν
    rw [hq_expand]
    exact (hcoef_expand s β ν).symm
  let incBulk : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ] Raw[S,M,d] :=
    Algebra.TensorProduct.includeRight (R := ℂ) (A := S ⊗[ℂ] AddMonoidAlgebra ℂ M)
      (B := NatBulkSuperPolynomialAlgebra ℂ d)
  let bulkMap : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ] coneBulkCompletedAlgebra data :=
    canon.comp incBulk
  have hBulk_eq : ∀ a : {n : ℕ // 0 < n},
      Bulk[data,d,a] = bulkMap (natBulkGenerator ℂ d a) := by
    intro a
    simp [bulkMap, incBulk, canon, Algebra.TensorProduct.one_def]
  have hWordBulk : ∀ ν : Idx[d],
      ((List.map (fun a : EvenIdx[d] => (natBulkGenerator ℂ d a.1) ^ (ν.1 a))
        (Finset.sort ν.1.support)).prod) *
      ((List.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)
        (Finset.sort ν.2)).prod) = Bbulk ν := by
    intro ν
    have hEvenList : ∀ L : List EvenIdx[d],
        (L.map (fun a : EvenIdx[d] => (natBulkGenerator ℂ d a.1) ^ (ν.1 a))).prod =
          ((L.map (fun a : EvenIdx[d] =>
            (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ) ^ (ν.1 a))).prod) ⊗ₜ[ℂ] 1 := by
      intro L
      induction L with
      | nil => simp [Algebra.TensorProduct.one_def]
      | cons a L ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [ih, natBulkGenerator_of_even ℂ d a.1 a.2, Algebra.TensorProduct.tmul_pow,
            Algebra.TensorProduct.tmul_mul_tmul]
          simp
    have hOddList : ∀ L : List OddIdx[d],
        (L.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)).prod =
          (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
            (L.map (fun a : OddIdx[d] =>
              ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))).prod := by
      intro L
      induction L with
      | nil => simp [Algebra.TensorProduct.one_def]
      | cons a L ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [ih, natBulkGenerator_of_odd ℂ d a.1 a.2, Algebra.TensorProduct.tmul_mul_tmul]
          simp
    have hMono : ((Finset.sort ν.1.support).map
          (fun a : EvenIdx[d] =>
            (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ) ^ (ν.1 a))).prod =
        MvPolynomial.monomial ν.1 (1 : ℂ) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
      rw [Finsupp.prod, Finset.prod_eq_multiset_prod]
      rw [← Multiset.prod_map_sort (r := fun a b : EvenIdx[d] => a ≤ b)
        (fun a => (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ) ^ (ν.1 a))
        ν.1.support.val]
      rfl
    have hOddBasis : ((Finset.sort ν.2).map
          (fun a : OddIdx[d] => ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))).prod =
        (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra ν.2 := by
      rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
      simp [List.map_map, Finsupp.coe_basisSingleOne, Function.comp_def]
    have hBbulk_eq : Bbulk ν =
        (MvPolynomial.monomial ν.1 (1 : ℂ)) ⊗ₜ[ℂ]
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra ν.2) := by
      change ((MvPolynomial.basisMonomials (EvenIdx[d]) ℂ).tensorProduct
        ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)) ν = _
      rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
    rw [hEvenList, hOddList, hMono, hOddBasis, hBbulk_eq,
      Algebra.TensorProduct.tmul_mul_tmul]
    simp
  have hWordCanon : ∀ ν : Idx[d],
      Word[(fun a => Bulk[data,d,a]), ν] =
        canon ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] Bbulk ν) := by
    intro ν
    have hEvenMap : ∀ L : List EvenIdx[d],
        (L.map (fun a : EvenIdx[d] => (Bulk[data,d,a.1]) ^ (ν.1 a))).prod =
          bulkMap ((L.map (fun a : EvenIdx[d] =>
            (natBulkGenerator ℂ d a.1) ^ (ν.1 a))).prod) := by
      intro L
      let Mlist := L.map (fun a : EvenIdx[d] =>
        (natBulkGenerator ℂ d a.1) ^ (ν.1 a))
      have hmap : L.map (fun a : EvenIdx[d] => (Bulk[data,d,a.1]) ^ (ν.1 a)) =
          Mlist.map (fun x => bulkMap x) := by
        dsimp [Mlist]
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        rw [hBulk_eq a.1]
        exact (map_pow bulkMap (natBulkGenerator ℂ d a.1) (ν.1 a)).symm
      rw [hmap]
      exact (map_list_prod bulkMap Mlist).symm
    have hOddMap : ∀ L : List OddIdx[d],
        (L.map (fun a : OddIdx[d] => Bulk[data,d,a.1])).prod =
          bulkMap ((L.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)).prod) := by
      intro L
      have hmap : L.map (fun a : OddIdx[d] => Bulk[data,d,a.1]) =
          (L.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)).map (fun x => bulkMap x) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        exact hBulk_eq a.1
      rw [hmap]
      exact (map_list_prod bulkMap (L.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1))).symm
    change ((List.map (fun a : EvenIdx[d] => (Bulk[data,d,a.1]) ^ (ν.1 a))
        (Finset.sort ν.1.support)).prod) *
      ((List.map (fun a : OddIdx[d] => Bulk[data,d,a.1])
        (Finset.sort ν.2)).prod) = _
    rw [hEvenMap, hOddMap, ← map_mul, ← hWordBulk ν]
    simp [bulkMap, incBulk, canon, Algebra.TensorProduct.one_def]
  have hterm_eq : ∀ (c : S) (β : M) (ν : Idx[d]),
      Scal[data,c] * Curve[data,β] * Word[(fun a => Bulk[data,d,a]), ν] =
        canon ((c ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] Bbulk ν) := by
    intro c β ν
    rw [hWordCanon ν]
    rw [← map_mul, ← map_mul]
    congr 1
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hsum_canon : s.sum (fun t c =>
      Scal[data,c] * Curve[data,t.1] * Word[(fun a => Bulk[data,d,a]), t.2]) =
      canon q := by
    have h1 : s.sum (fun t c =>
        Scal[data,c] * Curve[data,t.1] * Word[(fun a => Bulk[data,d,a]), t.2]) =
        s.sum (fun t c => canon (rawf t c)) := by
      apply Finsupp.sum_congr
      intro t ht
      exact hterm_eq (s t) t.1 t.2
    have h2 : s.sum (fun t c => canon (rawf t c)) = canon (s.sum rawf) := by
      change (∑ t ∈ s.support, canon (rawf t (s t))) =
        canon (∑ t ∈ s.support, rawf t (s t))
      simp only [map_sum]
    have h3 : canon (s.sum rawf) = canon q := by
      rw [← hq_expand]
    exact h1.trans (h2.trans h3)
  refine ⟨s, ?_, ?_⟩
  · rw [hsum_canon]
    exact hZ_N
  · intro β ν hlevel
    rw [hcoef_s β ν]
    exact hq_coeff β ν (le_trans hlevel (le_max_right N N'))

end HodgeAtoms

