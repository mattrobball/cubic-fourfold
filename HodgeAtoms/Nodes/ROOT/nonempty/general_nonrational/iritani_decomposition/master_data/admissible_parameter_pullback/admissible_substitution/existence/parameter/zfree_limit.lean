module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.monomial_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_mem_grade
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

public noncomputable section

open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "Raw[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- An element of a cone-bulk completion whose cone-bulk coefficients all lie in a graded
submodule `S₀` of `S` lies in `IsConeBulkCoefficientLimit data e S₀`. -/
theorem isConeBulkCoefficientLimit_of_coneBulkCoefficient_mem
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (S₀ : Submodule R S)
    (hS₀ : ∀ (c : ⨁ w : ℤ, GS w), DirectSum.coeAddMonoidHom GS c ∈ S₀ →
      ∀ w : ℤ, (c w : S) ∈ S₀)
    (x : A)
    (hx : ∀ (c : M) (mb : BulkIndex[d]), coneBulkCoefficient data c mb (e x) ∈ S₀) :
    IsConeBulkCoefficientLimit data e S₀ x := by
  have hrep_le : ∀ {P : Type} [Ring P] [Algebra R P] {G : ℤ → Submodule R P}
      {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
      {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
      {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
      (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) (k : ℕ)
      (xw : (q.quotientTower w).lim) (y0 : G w),
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) k (xw.val k) =
        Submodule.Quotient.mk y0 →
      (∀ L ≤ k, TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) L (xw.val L) =
        Submodule.Quotient.mk y0) ∧
      (∀ n ≤ k, (q.quotientTower w).limπ n xw =
        (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y0)) := by
    intro P _ _ G K J alg_mem hmul q w k xw y0 hy0
    have hπ_top : TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) k y0 =
        (q.quotientTower w).limπ k xw := by
      apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) k).injective
      rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply, hy0]
    refine ⟨fun L hL => ?_, fun n hn => ?_⟩
    · have hπL : (q.quotientTower w).limπ L xw =
          TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) L y0 :=
        (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hL hπ_top).symm
      rw [← TauCeti.ModuleTower.limπ_apply, hπL, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    · have hπn : (q.quotientTower w).limπ n xw =
          TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n y0 :=
        (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hn hπ_top).symm
      rw [hπn]
      exact (LinearMap.congr_fun
        (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (q.kernel_antitone w) n) y0).symm
  have hlim_eq : ∀ {P : Type} [Ring P] [Algebra R P] {G : ℤ → Submodule R P}
      {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
      {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
      {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
      (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) (n : ℕ)
      (y0 y : G w), ((y : P) - (y0 : P)) ∈ J n →
      (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y0) =
        (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y) := by
    intro P _ _ G K J alg_mem hmul q w n y0 y hJ
    symm
    apply sub_eq_zero.mp
    have hsub : (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y) -
        (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y0) =
        (q.quotientTower w).limπ n
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (y - y0)) := by
      have h1 : TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (y - y0) =
          TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y -
          TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) y0 :=
        map_sub (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)) y y0
      exact ((congrArg ((q.quotientTower w).limπ n) h1).trans
        (map_sub ((q.quotientTower w).limπ n) _ _)).symm
    rw [hsub]
    exact (limπ_toLimQuotients_eq_zero_iff_mem q w n (y - y0)).mpr hJ
  rw [isConeBulkCoefficientLimit_iff_degreewiseLimitIn]
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  let ex' : ⨁ u : ℤ, ↥((data.quotData.quotientTower u).lim) := e x
  have hex_sum : e x = ∑ u ∈ ex'.support,
      degreewiseCompletionOf data.quotData u (degreewiseCompletionComponent data.quotData (e x) u) := by
    have hsum : ex' = ∑ u ∈ ex'.support,
        DirectSum.of (fun v => ↥((data.quotData.quotientTower v).lim)) u (ex' u) :=
      (DirectSum.sum_support_of ex').symm
    change ex' = _
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degreewiseCompletionOf, degreewiseCompletionComponent_eq_apply]
    rfl
  have hcomp_mem : ∀ (u : ℤ) (c : M) (mb : BulkIndex[d]),
      coneBulkCoefficient data c mb
        (degreewiseCompletionOf data.quotData u (degreewiseCompletionComponent data.quotData (e x) u)) ∈
          GS (u - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
    intro u c mb
    refine coneBulkCoefficient_mem_of_degree data u _ (fun v hv => ?_) c mb
    rw [degreewiseCompletionComponent_eq_apply]
    change (DirectSum.lof R ℤ (fun i => ↥((data.quotData.quotientTower i).lim)) u
      (degreewiseCompletionComponent data.quotData (e x) u)) v = 0
    rw [DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne (β := fun i => ↥((data.quotData.quotientTower i).lim)) u v _ hv
  have hcomp_S₀ : ∀ (w : ℤ) (c : M) (mb : BulkIndex[d]),
      coneBulkCoefficient data c mb
        (degreewiseCompletionOf data.quotData w (degreewiseCompletionComponent data.quotData (e x) w)) ∈ S₀ := by
    intro w c mb
    by_cases hw : w ∈ ex'.support
    · let elem : ℤ → ⨁ v : ℤ, GS v := fun u =>
        DirectSum.of (fun v => ↥(GS v)) (u - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
          ⟨coneBulkCoefficient data c mb
            (degreewiseCompletionOf data.quotData u
              (degreewiseCompletionComponent data.quotData (e x) u)),
           hcomp_mem u c mb⟩
      let csum : ⨁ v : ℤ, GS v := ∑ u ∈ ex'.support, elem u
      have hcsum_coe : DirectSum.coeAddMonoidHom GS csum = coneBulkCoefficient data c mb (e x) := by
        rw [map_sum, hex_sum, map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [elem]
        rw [DirectSum.coeAddMonoidHom_of]
      have hmem := hS₀ csum (hcsum_coe.symm ▸ hx c mb)
        (w - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
      have hval : (csum (w - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) : S) =
          coneBulkCoefficient data c mb
            (degreewiseCompletionOf data.quotData w
              (degreewiseCompletionComponent data.quotData (e x) w)) := by
        dsimp only [csum]
        rw [DirectSum.sum_apply, Finset.sum_eq_single w]
        · dsimp only [elem]
          rw [DirectSum.of_eq_same]
        · intro u _ hu
          dsimp only [elem]
          have hne : u - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 ≠
              w - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by
            intro heq; apply hu; omega
          rw [DirectSum.of_eq_of_ne _ _ _ hne.symm]
        · intro hnot; exact absurd hw hnot
      rwa [hval] at hmem
    · have h0 : degreewiseCompletionComponent data.quotData (e x) w = 0 := by
        rw [degreewiseCompletionComponent_eq_apply]
        exact DFinsupp.notMem_support_iff.mp hw
      rw [h0, map_zero, map_zero]
      exact S₀.zero_mem
  have hfin_raw : ∀ z : Raw[R, S, M, d],
      {α : M × BulkIndex[d] | coneTensorCoefficient (R := R) (S := S) (M := M) d α.1 α.2 z ≠ 0}.Finite := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      refine (h₁.union h₂).subset fun α hα => ?_
      simp only [Set.mem_ofPred_eq, map_add] at hα
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hα (by rw [hnot.1, hnot.2, add_zero])
    | tmul z' b =>
      induction z' using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul]
        refine (h₁.union h₂).subset fun α hα => ?_
        simp only [Set.mem_ofPred_eq, map_add] at hα
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        exact hα (by rw [hnot.1, hnot.2, add_zero])
      | tmul s m =>
        refine (m.coeff.support.finite_toSet.prod (B.repr b).support.finite_toSet).subset fun α hα => ?_
        simp only [Set.mem_ofPred_eq, coneTensorCoefficient_tmul] at hα
        refine ⟨Finsupp.mem_support_iff.mpr fun hm => hα ?_,
                Finsupp.mem_support_iff.mpr fun hb => hα ?_⟩
        · rw [hm, zero_smul, smul_zero]
        · change (B.repr b α.2) • (m.coeff α.1 • s) = 0
          rw [hb, zero_smul]
  intro w n
  let xw := degreewiseCompletionComponent data.quotData (e x) w
  obtain ⟨y0, hy0⟩ := degreewiseCompletion_exists_rep data.quotData (n + 2) w xw
  obtain ⟨hrep_lower, hlim_lower⟩ := hrep_le data.quotData w (n + 2) xw y0 hy0
  let Surv : M → BulkIndex[d] → Prop := fun q mb =>
    wt q < ((n + 1 : ℕ) : ℝ) ∧
      ((∀ a : EvenIdx[d], (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧
          (n + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n))
  let T : Finset (M × BulkIndex[d]) := (hfin_raw y0.1).toFinset.filter (fun α => Surv α.1 α.2)
  let term : M × BulkIndex[d] → Raw[R, S, M, d] := fun α =>
    (coneTensorCoefficient (R := R) (S := S) (M := M) d α.1 α.2 y0.1 ⊗ₜ[R]
      AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] B α.2
  have hterm_gr : ∀ α : M × BulkIndex[d], term α ∈ data.grading w := by
    intro α
    have hs : coneTensorCoefficient (R := R) (S := S) (M := M) d α.1 α.2 y0.1 ∈
        GS (w - degM α.1 - (CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1) :=
      coneTensorCoefficient_mem_grade R S GS M degM wt d data w α.1 α.2 y0.1 y0.2
    have hm : AddMonoidAlgebra.single α.1 (1 : R) ∈ AddMonoidAlgebra.gradeBy R degM (degM α.1) := by
      intro q hq
      have hne := Finsupp.mem_support_iff.mp hq
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
      split_ifs at hne with hqa
      · exact congrArg degM hqa.symm
      · exact absurd rfl hne
    have hb_hom : B α.2 ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d
        (CountableSuperPolynomialAlgebra.monomialBidegree d α.2) :=
      Submodule.subset_span ⟨α.2, rfl, rfl⟩
    have hb : B α.2 ∈ ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d
        ((CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1, p) :=
      le_iSup (fun p => CountableSuperPolynomialAlgebra.homogeneousComponent R d
        ((CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1, p))
        (CountableSuperPolynomialAlgebra.monomialBidegree d α.2).2 hb_hom
    obtain ⟨hS_int, hG_eq⟩ := data.grading_eq
    let Gs : TauCeti.InternalGrading R S ℤ := ⟨GS, hS_int⟩
    let Gm : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let Gb : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
      ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (u, p),
        (superPolyBulkFiltration R d).2.1⟩
    have hw_eq : ((w - degM α.1 - (CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1) +
        degM α.1) + (CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1 = w := by ring
    rw [hG_eq, ← hw_eq]
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct (Gs.tensorProduct Gm) Gb
      (TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm hs hm) hb
  let y : data.grading w := ⟨∑ α ∈ T, term α, (data.grading w).sum_mem fun α _ => hterm_gr α⟩
  have hcoef_surv : ∀ α : M × BulkIndex[d], Surv α.1 α.2 →
      coneTensorCoefficient (R := R) (S := S) (M := M) d α.1 α.2 y0.1 ∈ S₀ := by
    intro α hsurv
    have hL : coneBulkCoefficientLevel wt α.1 α.2 ≤ n + 2 :=
      coneBulkCoefficientLevel_le_of_surviving (wt := wt) (d := d) α.1 α.2 n hsurv.1 hsurv.2
    have hrepL := hrep_lower (coneBulkCoefficientLevel wt α.1 α.2) hL
    have heq : coneBulkCoefficient data α.1 α.2 (degreewiseCompletionOf data.quotData w xw) =
        coneTensorCoefficient (R := R) (S := S) (M := M) d α.1 α.2 y0.1 := by
      rw [coneBulkCoefficient_eq_levelLift]
      exact degreewiseCompletionLevelLift_of data.quotData (coneBulkCoefficientLevel wt α.1 α.2)
        (coneTensorCoefficient (R := R) (S := S) (M := M) d α.1 α.2)
        (coneTensorCoefficient_eq_zero_of_mem data α.1 α.2) w xw y0 hrepL
    rw [← heq]
    exact hcomp_S₀ w α.1 α.2
  refine ⟨y, ?_, ?_⟩
  · show (∑ α ∈ T, term α) ∈ _
    refine Submodule.sum_mem _ fun α hα => ?_
    have hsurv : Surv α.1 α.2 := (Finset.mem_filter.mp hα).2
    refine Submodule.mem_comap.mpr ?_
    dsimp only [term]
    rw [LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    exact Submodule.subset_span ⟨coneTensorCoefficient (R := R) (S := S) (M := M) d α.1 α.2 y0.1,
      hcoef_surv α hsurv, AddMonoidAlgebra.single α.1 (1 : R),
      bulkSuperParityEquiv R d (B α.2), Submodule.mem_top, rfl⟩
  · refine (hlim_lower n (by omega)).trans (hlim_eq data.quotData w n y0 y ?_)
    refine mem_level_of_coneTensorCoefficient_eq_zero data n ((y : Raw[R, S, M, d]) - y0.1)
      fun q mb hwt hb => ?_
    have hsurv : Surv q mb := ⟨hwt, hb⟩
    rw [map_sub]
    change coneTensorCoefficient (R := R) (S := S) (M := M) d q mb (∑ α ∈ T, term α) -
      coneTensorCoefficient (R := R) (S := S) (M := M) d q mb y0.1 = 0
    rw [map_sum]
    by_cases hmem : (q, mb) ∈ T
    · rw [Finset.sum_eq_single (q, mb)]
      · dsimp only [term]
        rw [coneTensorCoefficient_basis d q q mb mb, ite_eq_left ⟨rfl, rfl⟩, sub_self]
      · intro α _ hne
        dsimp only [term]
        rw [coneTensorCoefficient_basis d q α.1 mb α.2, ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext h2 h1)
      · intro hnot; exact absurd hmem hnot
    · have hy0_zero : coneTensorCoefficient (R := R) (S := S) (M := M) d q mb y0.1 = 0 := by
        by_contra hne
        apply hmem
        exact Finset.mem_filter.mpr ⟨(hfin_raw y0.1).mem_toFinset.mpr hne, hsurv⟩
      have hsum_zero : ∑ α ∈ T,
          coneTensorCoefficient (R := R) (S := S) (M := M) d q mb (term α) = 0 := by
        refine Finset.sum_eq_zero fun α hα => ?_
        dsimp only [term]
        rw [coneTensorCoefficient_basis d q α.1 mb α.2, ite_eq_right]
        rintro ⟨h1, h2⟩
        apply hmem
        have : α = (q, mb) := Prod.ext h2 h1
        rwa [← this]
      rw [hsum_zero, hy0_zero, sub_self]

/-- Any `R`-linear combination of elements in `IsConeBulkCoefficientLimit data e S₀` again lies in
`IsConeBulkCoefficientLimit data e S₀`. -/
theorem isConeBulkCoefficientLimit_sum
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (S₀ : Submodule R S) {ι : Type*} (s : Finset ι) (c : ι → R) (f : ι → A)
    (hf : ∀ i ∈ s, IsConeBulkCoefficientLimit data e S₀ (f i)) :
    IsConeBulkCoefficientLimit data e S₀ (∑ i ∈ s, c i • f i) := by
  have hlim_sum : ∀ {P : Type} [Ring P] [Algebra R P] {G : ℤ → Submodule R P}
      {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
      {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
      {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
      (q : QuotientComponentProductData G K J alg_mem hmul) (T : Submodule R P)
      (t : Finset ι) (g : ι → degreewiseBulkCoordinateCompletion q),
      (∀ i ∈ t, degreewiseLimitIn q T (g i)) →
      degreewiseLimitIn q T (∑ i ∈ t, c i • g i) := by
    intro P _ _ G K J alg_mem hmul q T t g hg w n
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0, Submodule.zero_mem T, ?_⟩
      have h0 : degreewiseCompletionComponent q (∑ i ∈ (∅ : Finset ι), c i • g i) w = 0 := by
        rw [Finset.sum_empty, degreewiseCompletionComponent_eq_apply]
        exact DirectSum.zero_apply w
      rw [h0, map_zero]
      have hz : TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) 0 = 0 :=
        map_zero (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w))
      exact ((congrArg ((q.quotientTower w).limπ n) hz).trans
        (map_zero ((q.quotientTower w).limπ n))).symm
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      obtain ⟨ya, hyaT, hya⟩ := hg a (Finset.mem_insert_self a t) w n
      obtain ⟨ys, hysT, hys⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      refine ⟨c a • ya + ys, T.add_mem (T.smul_mem (c a) hyaT) hysT, ?_⟩
      have hcomp : degreewiseCompletionComponent q (c a • g a + ∑ i ∈ t, c i • g i) w =
          c a • degreewiseCompletionComponent q (g a) w +
            degreewiseCompletionComponent q (∑ i ∈ t, c i • g i) w := by
        rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply,
          degreewiseCompletionComponent_eq_apply]
        exact (DFinsupp.add_apply _ _ w).trans
          (congrArg (· + _) (DFinsupp.smul_apply (c a) _ w))
      rw [hcomp, map_add, map_smul, hya, hys]
      have hlin : TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (c a • ya + ys) =
          c a • TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) ya +
            TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) ys := by
        rw [map_add, map_smul]
      exact ((congrArg ((q.quotientTower w).limπ n) hlin).trans
        ((map_add ((q.quotientTower w).limπ n) _ _).trans
          (congrArg (· + _) (map_smul ((q.quotientTower w).limπ n) (c a) _)))).symm
  rw [isConeBulkCoefficientLimit_iff_degreewiseLimitIn, map_sum]
  simp only [map_smul]
  exact hlim_sum data.quotData _ s (fun i => e (f i))
    (fun i hi => (isConeBulkCoefficientLimit_iff_degreewiseLimitIn data e S₀ (f i)).mp (hf i hi))

/-- Every cone-bulk coefficient of an element satisfying `HasBulkSeries` has vanishing `z^m a^k`
coefficients for all `m > 0` and all `k`. -/
theorem coneBulkCoefficient_zfree_of_hasBulkSeries
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {K : Type} [Fintype K] (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
    (u : M → (K →₀ ℕ) → ℤ → ℂ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (x : coneBulkCompletedAlgebra data),
      HasBulkSeries laur data τIndex stride u x →
      ∀ (β : M) (mb : BulkIndex[d]) (m : ℕ), 0 < m → ∀ k : ℤ,
        laur.presentation.coefficient m k (coneBulkCoefficient data β mb x) = 0 := by
  let := laur.commRing
  let := laur.algebra
  intro x hx β mb m hm k
  obtain ⟨hfin, hcoeff⟩ := (hasBulkSeries_iff laur data τIndex stride u x).mp hx
  by_cases hbad : (∃ a ∈ mb.1.support, a.val ∉ Finset.univ.map τIndex) ∨
      (∃ a ∈ mb.2, a.val ∉ Finset.univ.map τIndex)
  · rw [(mem_finiteConeBulkCompletion data (Finset.univ.map τIndex) x).mp hfin β mb hbad, map_zero]
  · push Not at hbad
    let n : K →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j =>
      if he : Even (d (τIndex j)) then mb.1 ⟨τIndex j, he⟩
      else if ho : Odd (d (τIndex j)) then (if ⟨τIndex j, ho⟩ ∈ mb.2 then 1 else 0)
      else 0
    have hn_apply : ∀ j : K, n j =
        if he : Even (d (τIndex j)) then mb.1 ⟨τIndex j, he⟩
        else if ho : Odd (d (τIndex j)) then (if ⟨τIndex j, ho⟩ ∈ mb.2 then 1 else 0)
        else 0 := fun _ => rfl
    have hn_odd : ∀ j : K, Odd (d (τIndex j)) → n j ≤ 1 := by
      intro j ho
      rw [hn_apply, dite_eq_right (Nat.not_even_iff_odd.mpr ho), dite_eq_left ho]
      split_ifs <;> omega
    have hmap : ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (d j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (d j))) = mb := by
      apply Prod.ext
      · ext a
        rw [Finsupp.subtypeDomain_apply]
        by_cases ha : a.val ∈ Finset.univ.map τIndex
        · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ha
          have ha_eq : a = ⟨τIndex j, hj ▸ a.2⟩ := Subtype.ext hj.symm
          rw [← hj, Finsupp.mapDomain_apply_of_injective τIndex.injective, hn_apply,
            dite_eq_left (hj ▸ a.2), ← ha_eq]
        · have hmb0 : mb.1 a = 0 := by
            by_contra hne
            exact ha (hbad.1 a (Finsupp.mem_support_iff.mpr hne))
          have hmd0 : Finsupp.mapDomain τIndex n a.val = 0 := by
            by_contra hne
            have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            exact ha (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
          rw [hmd0, hmb0]
      · ext a
        rw [Finset.mem_subtype, Finsupp.mem_support_iff]
        by_cases ha : a.val ∈ Finset.univ.map τIndex
        · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ha
          have ha_eq : a = ⟨τIndex j, hj ▸ a.2⟩ := Subtype.ext hj.symm
          rw [← hj, Finsupp.mapDomain_apply_of_injective τIndex.injective, hn_apply,
            dite_eq_right (Nat.not_even_iff_odd.mpr (hj ▸ a.2)), dite_eq_left (hj ▸ a.2), ← ha_eq]
          split_ifs with h <;> simp [h]
        · have hmb0 : a ∉ mb.2 := fun hmem => ha (hbad.2 a hmem)
          have hmd0 : Finsupp.mapDomain τIndex n a.val = 0 := by
            by_contra hne
            have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            exact ha (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
          simp [hmd0, hmb0]
    rw [← hmap, hcoeff β n m k hn_odd, ite_eq_right fun h => Nat.ne_of_gt hm h.1]

/-- An element of a cone-bulk completion over `blowupLaurent ℂ r` satisfying `HasBulkSeries`
lies in the `z`-free coefficient limit `IsConeBulkCoefficientLimit data e (blowupLaurentZFree ℂ r)`. -/
theorem isConeBulkCoefficientLimit_blowupLaurentZFree_of_hasBulkSeries
    (r : ℤ) {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} :
    letI := (blowupLaurent ℂ r).commRing
    letI := (blowupLaurent ℂ r).algebra
    ∀ (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ r).carrier
        (blowupLaurent ℂ r).grading M degM wt d)
      {A : Type} [Ring A] [Algebra ℂ A]
      (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      {K : Type} [Fintype K] (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
      (u : M → (K →₀ ℕ) → ℤ → ℂ) (x : A),
      HasBulkSeries (blowupLaurent ℂ r) data τIndex stride u (e x) →
      IsConeBulkCoefficientLimit data e (blowupLaurentZFree ℂ r) x := by
  let := (blowupLaurent ℂ r).commRing
  let := (blowupLaurent ℂ r).algebra
  intro data A _ _ e K _ τIndex stride u x hx
  have hhom : ∀ (c : ⨁ w : ℤ, (blowupLaurent ℂ r).grading w),
      DirectSum.coeAddMonoidHom (blowupLaurent ℂ r).grading c ∈ blowupLaurentZFree ℂ r →
      ∀ w : ℤ, (c w : (blowupLaurent ℂ r).carrier) ∈ blowupLaurentZFree ℂ r := by
    intro c hc w
    let p := (blowupLaurent ℂ r).presentation
    have hzero : ∀ (v : ℤ) (y : (blowupLaurent ℂ r).grading v) (j : ℕ) (k : ℤ),
        v ≠ (j : ℤ) * 2 + k * (if Even r then (-2 : ℤ) else -1) →
        p.coefficient j k (y : (blowupLaurent ℂ r).carrier) = 0 := by
      intro v y j k hne
      have h := p.coefficient_eq_zero j k v ((p.degreeEquiv v).symm y) hne
      rwa [LinearEquiv.apply_symm_apply] at h
    rw [mem_blowupLaurentZFree_iff] at hc ⊢
    intro j hj k
    by_cases hw : w = (j : ℤ) * 2 + k * (if Even r then (-2 : ℤ) else -1)
    · subst hw
      have hsum : p.coefficient j k (DirectSum.coeAddMonoidHom (blowupLaurent ℂ r).grading c) =
          p.coefficient j k (c ((j : ℤ) * 2 + k * (if Even r then (-2 : ℤ) else -1)) :
            (blowupLaurent ℂ r).carrier) := by
        conv_lhs => rw [← DirectSum.sum_support_of c]
        rw [map_sum, map_sum,
          Finset.sum_eq_single ((j : ℤ) * 2 + k * (if Even r then (-2 : ℤ) else -1))]
        · rw [DirectSum.coeAddMonoidHom_of]
        · intro v _ hv
          rw [DirectSum.coeAddMonoidHom_of]
          exact hzero v (c v) j k hv
        · intro hnot
          simp only [DFinsupp.notMem_support_iff.mp hnot, map_zero]
      rw [← hsum]
      exact hc j hj k
    · exact hzero w (c w) j k hw
  refine isConeBulkCoefficientLimit_of_coneBulkCoefficient_mem data e (blowupLaurentZFree ℂ r)
    hhom x fun β mb => ?_
  rw [mem_blowupLaurentZFree_iff]
  intro m hm k
  exact coneBulkCoefficient_zfree_of_hasBulkSeries (blowupLaurent ℂ r) data τIndex stride u (e x)
    hx β mb m hm k

end HodgeAtoms.BlowupCoefficientRings
