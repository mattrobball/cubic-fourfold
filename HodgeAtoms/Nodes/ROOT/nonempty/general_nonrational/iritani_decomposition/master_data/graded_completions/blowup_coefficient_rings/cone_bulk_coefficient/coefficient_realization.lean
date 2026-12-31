module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import TauCeti.Algebra.MonoidAlgebra.Supported
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Classical TensorProduct DirectSum

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}

/-- Every arbitrary family of cone-bulk coefficients in the prescribed degree `w` is realized
by an element of the cone-bulk completion, without any restriction to finitely many variables. -/
theorem exists_coneBulkCoefficient {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (hfin : ∀ B : ℝ, {β | wt β < B}.Finite) (w : ℤ)
    (c : M → (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) → S)
    (hc : ∀ β ν, c β ν ∈ GS (w - degM β -
      (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1)) :
    ∃ x : coneBulkCompletedAlgebra data,
      ∀ β ν, coneBulkCoefficient data β ν x = c β ν := by
  classical
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let BulkIdx : Type := (E →₀ ℕ) × Finset O
  let SM : Type := S ⊗[ℂ] AddMonoidAlgebra ℂ M
  let SuperPoly : Type := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
  let Raw : Type := SM ⊗[ℂ] SuperPoly
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra ℂ SuperPoly := Algebra.TensorProduct.instAlgebra
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra ℂ SM := Algebra.TensorProduct.instAlgebra
  letI : Ring Raw := Algebra.TensorProduct.instRing
  letI : Algebra ℂ Raw := Algebra.TensorProduct.instAlgebra
  let B : Module.Basis BulkIdx ℂ SuperPoly :=
    (MvPolynomial.basisMonomials E ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra
  let term : M → BulkIdx → Raw := fun β ν =>
    (c β ν ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] B ν
  have hterm_gr : ∀ β ν, term β ν ∈ data.grading w := by
    intro β ν
    obtain ⟨hS_int, hG_eq⟩ := data.grading_eq
    let Gs : TauCeti.InternalGrading ℂ S ℤ := ⟨GS, hS_int⟩
    let Gm : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy ℂ degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let Gb : TauCeti.InternalGrading ℂ SuperPoly ℤ :=
      ⟨fun u => ⨆ p : ZMod 2,
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (u, p),
        (superPolyBulkFiltration ℂ d).2.1⟩
    let bd : ℤ := (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1
    let bp : ZMod 2 := (CountableSuperPolynomialAlgebra.monomialBidegree d ν).2
    have hm : AddMonoidAlgebra.single β (1 : ℂ) ∈
        AddMonoidAlgebra.gradeBy ℂ degM (degM β) :=
      AddMonoidAlgebra.single_mem_gradeBy degM β (1 : ℂ)
    have hB_hom : B ν ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (bd, bp) := by
      dsimp only [bd, bp]
      exact Submodule.subset_span ⟨ν, rfl, rfl⟩
    have hb : B ν ∈ ⨆ p : ZMod 2,
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (bd, p) :=
      le_iSup (fun p => CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (bd, p))
        bp hB_hom
    have hw_eq : ((w - degM β - bd) + degM β) + bd = w := by ring
    rw [hG_eq, ← hw_eq]
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct (Gs.tensorProduct Gm) Gb
      (TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm (hc β ν) hm) hb
  let Surv : ℕ → Set BulkIdx := fun N =>
    {ν | (∀ a : E, (a.1.1 ≤ N + 1 → ν.1 a < N + 1) ∧
          (N + 1 < a.1.1 → ν.1 a = 0)) ∧
         (∀ a ∈ ν.2, a.1.1 ≤ N + 1 ∧ 0 < N)}
  have hSurv_fin : ∀ N, (Surv N).Finite := by
    intro N
    simpa only [Surv, E, O, BulkIdx] using
      (superPolyBulkFiltration ℂ d).2.2.2.2.2.2.2.1 N
  have hSurv_mono : ∀ N : ℕ, Surv N ⊆ Surv (N + 1) := by
    intro N ν hν
    rcases hν with ⟨hE, hO⟩
    refine ⟨fun a => ⟨fun hle => ?_, fun hgt => (hE a).2 (by omega)⟩,
      fun a ha => ⟨le_trans (hO a ha).1 (Nat.le_succ _), Nat.zero_lt_succ _⟩⟩
    by_cases h1 : a.1.1 ≤ N + 1
    · exact lt_of_lt_of_le ((hE a).1 h1) (Nat.le_succ _)
    · rw [(hE a).2 (by omega)]
      omega
  let Mfin : ℕ → Finset M := fun N => (hfin ((N + 1 : ℕ) : ℝ)).toFinset
  let Nfin : ℕ → Finset BulkIdx := fun N => (hSurv_fin N).toFinset
  let Pfin : ℕ → Finset (M × BulkIdx) := fun N => Mfin N ×ˢ Nfin N
  have hPfin_sub : ∀ N, Pfin N ⊆ Pfin (N + 1) := by
    intro N p hp
    simp only [Pfin, Finset.mem_product] at hp ⊢
    refine ⟨?_, ?_⟩
    · simp only [Mfin, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp ⊢
      exact lt_of_lt_of_le hp.1 (by exact_mod_cast Nat.le_succ (N + 1))
    · simp only [Nfin, Set.Finite.mem_toFinset] at hp ⊢
      exact hSurv_mono N hp.2
  have hterm_J : ∀ N p, p ∈ Pfin (N + 1) → p ∉ Pfin N →
      term p.1 p.2 ∈ data.J N := by
    intro N p hp1 hp2
    have hcond : ((N + 1 : ℕ) : ℝ) ≤ wt p.1 ∨
        ¬ ((∀ a : E, (a.1.1 ≤ N + 1 → p.2.1 a < N + 1) ∧
              (N + 1 < a.1.1 → p.2.1 a = 0)) ∧
           (∀ a ∈ p.2.2, a.1.1 ≤ N + 1 ∧ 0 < N)) := by
      by_cases hβ : wt p.1 < ((N + 1 : ℕ) : ℝ)
      · right
        intro hsurv
        apply hp2
        simp only [Pfin, Finset.mem_product]
        refine ⟨?_, ?_⟩
        · simp only [Mfin, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
          exact hβ
        · simp only [Nfin, Set.Finite.mem_toFinset, Surv]
          exact hsurv
      · left
        exact le_of_not_gt hβ
    exact coneBulk_term_mem_ideal data N (c p.1 p.2) p.1 p.2 hcond
  let r : ℕ → data.grading w := fun N =>
    ⟨∑ p ∈ Pfin N, term p.1 p.2,
      (data.grading w).sum_mem fun p hp => hterm_gr p.1 p.2⟩
  letI : AddCommGroup ↥(data.grading w) := (data.grading w).addCommGroup
  let K : ∀ u : ℤ, ℕ → Submodule ℂ (data.grading u) := fun u n =>
    ((data.J n).restrictScalars ℂ).comap (data.grading u).subtype
  have hdiff : ∀ N, r (N + 1) - r N ∈ K w N := by
    intro N
    refine (data.quotData.kernel_iff w N (r (N + 1) - r N)).mpr ?_
    have hval : ((r (N + 1) - r N : data.grading w) : Raw) =
        (r (N + 1) : data.grading w).val - (r N : data.grading w).val := by
      rw [AddSubgroupClass.coe_sub]
    rw [hval]
    change ((∑ p ∈ Pfin (N + 1), term p.1 p.2) -
        ∑ p ∈ Pfin N, term p.1 p.2) ∈ data.J N
    rw [← Finset.sum_sdiff_eq_sub (hPfin_sub N)]
    exact Submodule.sum_mem _ fun p hp =>
      hterm_J N p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
  have hcompat : ∀ N, (data.quotData.quotientTower w).transition N
      (TauCeti.ModuleTower.quotientsπ (K w) (data.quotData.kernel_antitone w) (N + 1)
        (r (N + 1))) =
      TauCeti.ModuleTower.quotientsπ (K w) (data.quotData.kernel_antitone w) N (r N) := by
    intro N
    rw [quotientTower_transition_quotientsπ data.quotData w N (r (N + 1))]
    exact (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff
      (J := K w) (hJ := data.quotData.kernel_antitone w) (n := N)
      (x := r (N + 1)) (y := r N)).mpr (hdiff N)
  let y : (data.quotData.quotientTower w).lim :=
    ⟨fun N => TauCeti.ModuleTower.quotientsπ (K w) (data.quotData.kernel_antitone w) N (r N),
      (TauCeti.ModuleTower.mem_lim (F := data.quotData.quotientTower w)).mpr hcompat⟩
  let x : degreewiseBulkCoordinateCompletion data.quotData :=
    degreewiseCompletionOf data.quotData w y
  refine ⟨x, ?_⟩
  intro β ν
  let n : ℕ := coneBulkCoefficientLevel wt β ν
  let f := coneTensorCoefficient (R := ℂ) (S := S) (M := M) d β ν
  let hf : ∀ z ∈ data.J n, f z = 0 := by
    intro z hz
    exact coneTensorCoefficient_eq_zero_of_mem data β ν z hz
  have hcoeff : coneBulkCoefficient data β ν x =
      degreewiseCompletionLevelLift data.quotData n f hf x := by
    exact coneBulkCoefficient_eq_levelLift data β ν x
  have hrep : TauCeti.ModuleTower.quotientsObjEquiv (K w)
      (data.quotData.kernel_antitone w) n (y.val n) =
        Submodule.Quotient.mk (r n) := by
    exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ (K w)
      (data.quotData.kernel_antitone w) n (r n)
  have hmemPfin : (β, ν) ∈ Pfin n := by
    obtain ⟨hwtL, hsurvE, hsurvO⟩ :=
      coneBulk_mem_surv_coeffLevel (dτ := d) wt β ν
    simp only [Pfin, Finset.mem_product]
    refine ⟨?_, ?_⟩
    · simp only [Mfin, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact hwtL
    · simp only [Nfin, Set.Finite.mem_toFinset, Surv]
      exact ⟨hsurvE, hsurvO⟩
  have hsum_eval : (∑ p ∈ Pfin n, f (term p.1 p.2)) = c β ν := by
    rw [Finset.sum_eq_single (β, ν)]
    · dsimp only [f, term]
      rw [coneTensorCoefficient_basis d β β ν ν (c β ν)]
      simp
    · intro p hp hne
      dsimp only [f, term]
      rw [coneTensorCoefficient_basis d β p.1 ν p.2 (c p.1 p.2)]
      have hne' : ¬ (p.2 = ν ∧ p.1 = β) := by
        rintro ⟨h2, h1⟩
        exact hne (Prod.ext h1 h2)
      simp [hne']
    · intro hnot
      exact absurd hmemPfin hnot
  rw [hcoeff]
  change degreewiseCompletionLevelLift data.quotData n f hf
    (degreewiseCompletionOf data.quotData w y) = c β ν
  rw [degreewiseCompletionLevelLift_of data.quotData n f hf w y (r n) hrep]
  have hrval : ((r n : data.grading w) : Raw) =
      ∑ p ∈ Pfin n, term p.1 p.2 := rfl
  rw [hrval, map_sum]
  exact hsum_eval

end HodgeAtoms
