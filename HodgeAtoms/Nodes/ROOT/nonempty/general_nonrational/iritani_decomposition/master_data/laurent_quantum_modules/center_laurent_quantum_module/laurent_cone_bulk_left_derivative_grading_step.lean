module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperParityMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_lTensor_preserves_grading_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import TauCeti.RingTheory.GradedAlgebra.Generators
import TauCeti.Order.Hom.PowersetCard
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

/-- Raw grading step for a left bulk derivative: for cone-and-bulk completion data over a
general graded coefficient algebra and a linear map with the Kronecker generator values, the
vanishing on first-factor pure tensors and the parity-twisted product rule of the raw bulk
derivatives, the derivative at `j` sends the degree-`u` piece of the data grading into the
degree-`u + ((d j : ℤ) - 2)` piece. -/
@[blueprint "laurent_cone_bulk_left_derivative_grading_step"]
theorem laurentConeBulkLeftDerivativeGrading_step
    (K : Type) [CommRing K] [Algebra ℂ K] (GS : ℤ → Submodule ℂ K)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData ℂ K GS C degC wt d)
    (D : {a : ℕ // 0 < a} →
      (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)) →ₗ[ℂ]
      (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)))
    (hgen : ∀ j l, D j (((1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l) = if j = l then 1 else 0)
    (hkill : ∀ j (x : TensorProduct ℂ K (AddMonoidAlgebra ℂ C)),
      D j (x ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = 0)
    (hprod : ∀ j f g, D j (f * g) = D j f * g +
      (if Odd (d j) then
        TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) f else f) *
        D j g)
    (j : {a : ℕ // 0 < a}) (u : ℤ)
    (x : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d))
    (hx : x ∈ data.grading u) :
    D j x ∈ data.grading (u + ((d j : ℤ) - 2)) := by
  classical
  letI : Ring (TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instRing
  letI : Algebra ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) :=
    Algebra.TensorProduct.instAlgebra
  letI : Ring (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instRing
  letI : Algebra ℂ (TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) :=
    Algebra.TensorProduct.instAlgebra
  obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
  let GS_ig : TauCeti.InternalGrading ℂ K ℤ := ⟨GS, hS_int⟩
  let GM : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ C) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy ℂ degC, AddMonoidAlgebra.gradeBy.isInternal degC⟩
  let GB : TauCeti.InternalGrading ℂ (NatBulkSuperPolynomialAlgebra ℂ d) ℤ :=
    ⟨fun w => ⨆ p, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p),
      (superPolyBulkFiltration ℂ d).2.1⟩
  let GSM := GS_ig.tensorProduct GM
  let Gtot := GSM.tensorProduct GB
  have halg_mem := data.alg_mem
  have hdata_piece : ∀ w, data.grading w = Gtot.piece w := fun w => congrFun hgrad_eq w
  have h1P_data0 : (1 : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) ∈ data.grading 0 := by
    have h := halg_mem 1
    rw [map_one] at h
    exact h
  have h1P_piece0 : (1 : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (NatBulkSuperPolynomialAlgebra ℂ d)) ∈ Gtot.piece 0 := by
    rw [← hdata_piece 0]
    exact h1P_data0
  have hmul_mem_data : ∀ {a b : ℤ}
      {x y : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)},
      x ∈ data.grading a → y ∈ data.grading b → x * y ∈ data.grading (a + b) := by
    intro a b x y hx hy
    exact data.hmul a b ⟨x, hx⟩ ⟨y, hy⟩
  have honeB : (1 : NatBulkSuperPolynomialAlgebra ℂ d) ∈ GB.piece 0 :=
    (superPolyBulkFiltration ℂ d).2.2.1
  set e1 : TensorProduct ℂ K (AddMonoidAlgebra ℂ C) :=
    (1 : K) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C) with he1
  have htensor_mem_data : ∀ {u1 v : ℤ}
      {sm : TensorProduct ℂ K (AddMonoidAlgebra ℂ C)}
      {b : NatBulkSuperPolynomialAlgebra ℂ d},
      sm ∈ GSM.piece u1 → b ∈ GB.piece v →
        (sm ⊗ₜ[ℂ] b) ∈ data.grading (u1 + v) := by
    intro u1 v sm b hsm hb
    rw [hdata_piece (u1 + v)]
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm hb
  -- `(1 ⊗ 1)` is homogeneous of degree `0` in the first factor: its tensor with `1` is
  -- the unit of the total algebra, which lies in total degree `0`, and the tensor grading
  -- is internal.
  have he1_GSM0 : e1 ∈ GSM.piece 0 := by
    have hterm : ∀ i, ((DirectSum.decompose GSM.piece e1 i :
        TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
          (1 : NatBulkSuperPolynomialAlgebra ℂ d)) ∈ Gtot.piece i := by
      intro i
      have hmem := TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB
        (DirectSum.decompose GSM.piece e1 i).property honeB
      simpa using hmem
    have hsumP : (1 : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d)) =
        ∑ i ∈ (DirectSum.decompose GSM.piece e1).support,
          ((DirectSum.decompose GSM.piece e1 i :
            TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              (1 : NatBulkSuperPolynomialAlgebra ℂ d)) := by
      have h1e : (1 : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
            (NatBulkSuperPolynomialAlgebra ℂ d)) =
          e1 ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d) := by
        rw [he1]
        exact Algebra.TensorProduct.one_def.symm
      rw [h1e]
      conv_lhs => rw [← DirectSum.sum_support_decompose GSM.piece e1]
      rw [TensorProduct.sum_tmul]
    have hu_tmul : ∀ j, j ≠ 0 → ((DirectSum.decompose GSM.piece e1 j :
          TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (1 : NatBulkSuperPolynomialAlgebra ℂ d)) = 0 := by
      intro j hj
      by_cases hjsupp : j ∈ (DirectSum.decompose GSM.piece e1).support
      · have hcomp0 : (DirectSum.decompose Gtot.piece
            (1 : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
              (NatBulkSuperPolynomialAlgebra ℂ d)) j :
            TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
              (NatBulkSuperPolynomialAlgebra ℂ d)) = 0 :=
          DirectSum.decompose_of_mem_ne Gtot.piece h1P_piece0 (Ne.symm hj)
        have hcomp_eq : (DirectSum.decompose Gtot.piece
              (1 : TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
                (NatBulkSuperPolynomialAlgebra ℂ d)) j :
              TensorProduct ℂ (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
                (NatBulkSuperPolynomialAlgebra ℂ d)) =
            ((DirectSum.decompose GSM.piece e1 j :
              TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                (1 : NatBulkSuperPolynomialAlgebra ℂ d)) := by
          rw [hsumP, DirectSum.coe_decompose_sum]
          rw [Finset.sum_eq_single j]
          · exact DirectSum.decompose_of_mem_same Gtot.piece (hterm j)
          · intro i _ hij
            exact DirectSum.decompose_of_mem_ne Gtot.piece (hterm i) hij
          · intro hjnot
            exact (hjnot hjsupp).elim
        rw [hcomp0] at hcomp_eq
        exact hcomp_eq.symm
      · have hj0 : (DirectSum.decompose GSM.piece e1 j :
            TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) = 0 := by
          have h0 := DFinsupp.notMem_support_iff.mp hjsupp
          simp [h0]
        simp [hj0]
    have hu : ∀ j, j ≠ 0 → (DirectSum.decompose GSM.piece e1 j :
        TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) = 0 := by
      intro j hj
      obtain ⟨f, hf⟩ : ∃ f : (NatBulkSuperPolynomialAlgebra ℂ d) →ₗ[ℂ] ℂ, f 1 = 1 := by
        set B0 : Module.Basis
            (({a : {a : ℕ // 0 < a} // Even (d a)} →₀ ℕ) ×
              Finset {a : {a : ℕ // 0 < a} // Odd (d a)}) ℂ
            (NatBulkSuperPolynomialAlgebra ℂ d) :=
          (MvPolynomial.basisMonomials {a : {a : ℕ // 0 < a} // Even (d a)} ℂ).tensorProduct
            (Finsupp.basisSingleOne (R := ℂ)
              (ι := {a : {a : ℕ // 0 < a} // Odd (d a)})).ExteriorAlgebra with hB0
        have h1eq : (1 : NatBulkSuperPolynomialAlgebra ℂ d) = B0 (0, ∅) := by
          rw [hB0]
          simp [Module.Basis.tensorProduct_apply, ExteriorAlgebra.basis_apply,
            ← Algebra.TensorProduct.one_def]
        refine ⟨B0.coord (0, ∅), ?_⟩
        rw [h1eq]
        simp
      have h0 := congrArg (fun y => TensorProduct.rid ℂ
        (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
          (TensorProduct.map LinearMap.id f y)) (hu_tmul j hj)
      simp [TensorProduct.map_tmul, hf] at h0
      simp [h0]
    have he1_eq : e1 = (DirectSum.decompose GSM.piece e1 0 :
        TensorProduct ℂ K (AddMonoidAlgebra ℂ C)) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose GSM.piece e1]
      apply Finset.sum_eq_single 0
      · intro i _ hi0
        exact hu i hi0
      · intro h0not
        simp [DFinsupp.notMem_support_iff.mp h0not]
    rw [he1_eq]
    exact (DirectSum.decompose GSM.piece e1 0).property
  -- The bulk generators are homogeneous of degree `2 - d l` for the bulk grading.
  have hgenGB : ∀ l : {a : ℕ // 0 < a},
      natBulkGenerator ℂ d l ∈ GB.piece (2 - (d l : ℤ)) := by
    intro l
    show natBulkGenerator ℂ d l ∈
      (fun w => ⨆ p, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p))
        (2 - (d l : ℤ))
    by_cases hl : Even (d l)
    · rw [natBulkGenerator_of_even ℂ d l hl]
      apply Submodule.mem_iSup_of_mem (0 : ZMod 2)
      show (MvPolynomial.X (⟨l, hl⟩ : {a : {a : ℕ // 0 < a} // Even (d a)}) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ))) ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (2 - (d l : ℤ), 0)
      unfold CountableSuperPolynomialAlgebra.homogeneousComponent
      apply Submodule.subset_span
      refine ⟨(Finsupp.single (⟨l, hl⟩ : {a : {a : ℕ // 0 < a} // Even (d a)}) 1, ∅), ?_, ?_⟩
      · show CountableSuperPolynomialAlgebra.monomialBidegree d
          (Finsupp.single (⟨l, hl⟩ : {a : {a : ℕ // 0 < a} // Even (d a)}) 1, ∅) =
          (2 - (d l : ℤ), 0)
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
        simp
      · simp only [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
          ExteriorAlgebra.basis_apply, Finset.card_empty, ExteriorAlgebra.ιMulti_family]
        rfl
    · have hlodd : Odd (d l) := Nat.not_even_iff_odd.mp hl
      rw [natBulkGenerator_of_odd ℂ d l hlodd]
      apply Submodule.mem_iSup_of_mem (1 : ZMod 2)
      show ((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ
            (Finsupp.single (⟨l, hlodd⟩ : {a : {a : ℕ // 0 < a} // Odd (d a)}) (1 : ℂ))) ∈
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (2 - (d l : ℤ), 1)
      unfold CountableSuperPolynomialAlgebra.homogeneousComponent
      apply Submodule.subset_span
      refine ⟨(0, {⟨l, hlodd⟩}), ?_, ?_⟩
      · show CountableSuperPolynomialAlgebra.monomialBidegree d
          (0, {⟨l, hlodd⟩}) = (2 - (d l : ℤ), 1)
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
        simp
      · have ho : (Set.powersetCard.ofCard (Finset.card_singleton (⟨l, hlodd⟩ :
            {a : {a : ℕ // 0 < a} // Odd (d a)}))) =
            Set.powersetCard.ofSingleton ⟨l, hlodd⟩ := Subtype.ext rfl
        simp [Module.Basis.tensorProduct_apply, ExteriorAlgebra.basis_apply_ofCard, ho,
          ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
          Set.powersetCard.ofFinEmbEquiv_symm_ofSingleton]
  -- The bulk generators generate the bulk algebra.
  have hadjoinGB : Algebra.adjoin ℂ (Set.range (natBulkGenerator ℂ d)) = ⊤ := by
    let S : Subalgebra ℂ (NatBulkSuperPolynomialAlgebra ℂ d) :=
      Algebra.adjoin ℂ (Set.range (natBulkGenerator ℂ d))
    have hgen_mem : ∀ l : {a : ℕ // 0 < a}, natBulkGenerator ℂ d l ∈ S :=
      fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have hmv_mem : ∀ q : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ,
        (q ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ
          ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ))) ∈ S := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r =>
        have h1 : ((MvPolynomial.C r) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ))) =
            r • (1 : NatBulkSuperPolynomialAlgebra ℂ d) := by
          rw [MvPolynomial.C_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
            ← Algebra.TensorProduct.one_def]
        rw [h1]
        exact S.smul_mem S.one_mem r
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [TensorProduct.add_tmul]
        exact S.add_mem hp₁ hp₂
      | mul_X p e hp =>
        have hmul : ((p * MvPolynomial.X e) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ))) =
            ((p ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ
              ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ)))) *
              natBulkGenerator ℂ d e.1 := by
          rw [natBulkGenerator_of_even ℂ d e.1 e.2, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one]
        rw [hmul]
        exact S.mul_mem hp (hgen_mem e.1)
    have hext_mem : ∀ ξ : ExteriorAlgebra ℂ ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ),
        ((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ] ξ) ∈ S := by
      intro ξ
      induction ξ using ExteriorAlgebra.induction with
      | algebraMap r =>
        have h1 : ((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ]
            algebraMap ℂ (ExteriorAlgebra ℂ
              ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ)) r) =
            r • (1 : NatBulkSuperPolynomialAlgebra ℂ d) := by
          simp [Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.one_def]
        rw [h1]
        exact S.smul_mem S.one_mem r
      | ι v =>
        refine Finsupp.induction_linear v ?_ ?_ ?_
        · simp only [map_zero, TensorProduct.tmul_zero]
          exact S.zero_mem
        · intro v₁ v₂ hv₁ hv₂
          simp only [map_add, TensorProduct.tmul_add]
          exact S.add_mem hv₁ hv₂
        · intro o r
          have h1 : Finsupp.single o r = r • Finsupp.single o (1 : ℂ) := by
            simp [Finsupp.smul_single]
          rw [h1, map_smul, TensorProduct.tmul_smul]
          have h2 : ((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ]
              ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ))) =
              natBulkGenerator ℂ d o.1 := by
            rw [natBulkGenerator_of_odd ℂ d o.1 o.2]
          rw [h2]
          exact S.smul_mem (hgen_mem o.1) r
      | mul a b ha hb =>
        have hmul : ((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ]
            (a * b)) =
            (((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ] a)) *
              (((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ] b)) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hmul]
        exact S.mul_mem ha hb
      | add a b ha hb =>
        simp only [TensorProduct.tmul_add]
        exact S.add_mem ha hb
    rw [eq_top_iff]
    intro b hb
    clear hb
    change b ∈ S
    induction b using TensorProduct.inductionOn with
    | tmul q ξ =>
      have hfac : (q ⊗ₜ[ℂ] ξ) =
          ((q ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ
            ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ)))) *
            (((1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ] ξ)) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hfac]
      exact S.mul_mem (hmv_mem q) (hext_mem ξ)
    | add b₁ b₂ hb₁ hb₂ => exact S.add_mem hb₁ hb₂
  haveI : SetLike.GradedMonoid GB.piece :=
    { one_mem := (superPolyBulkFiltration ℂ d).2.2.1
      mul_mem := by
        intro i k a b ha hb
        exact (superPolyBulkFiltration ℂ d).2.2.2.1 i k ⟨a, ha⟩ ⟨b, hb⟩ }
  haveI : GradedAlgebra GB.piece :=
    DirectSum.IsInternal.gradedAlgebra (superPolyBulkFiltration ℂ d).2.1
  -- Graded induction on the bulk algebra: the pure derivative of a homogeneous bulk
  -- element of degree `v` lies in degree `v + ((d j : ℤ) - 2)`.
  have hpure : ∀ (v : ℤ) (b : NatBulkSuperPolynomialAlgebra ℂ d), b ∈ GB.piece v →
      D j (e1 ⊗ₜ[ℂ] b) ∈ data.grading (v + ((d j : ℤ) - 2)) := by
    have h1ℬ : (1 : NatBulkSuperPolynomialAlgebra ℂ d) ∈
        (data.grading (0 + ((d j : ℤ) - 2))).comap
          ((D j).comp (TensorProduct.mk ℂ
            (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
            (NatBulkSuperPolynomialAlgebra ℂ d) e1)) := by
      simp only [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply]
      rw [hkill j e1]
      exact Submodule.zero_mem _
    have hmulℬ : ∀ {i k : ℤ} {a b : NatBulkSuperPolynomialAlgebra ℂ d},
        a ∈ GB.piece i →
        a ∈ (data.grading (i + ((d j : ℤ) - 2))).comap
          ((D j).comp (TensorProduct.mk ℂ
            (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
            (NatBulkSuperPolynomialAlgebra ℂ d) e1)) →
        b ∈ GB.piece k →
        b ∈ (data.grading (k + ((d j : ℤ) - 2))).comap
          ((D j).comp (TensorProduct.mk ℂ
            (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
            (NatBulkSuperPolynomialAlgebra ℂ d) e1)) →
        a * b ∈ (data.grading ((i + k) + ((d j : ℤ) - 2))).comap
          ((D j).comp (TensorProduct.mk ℂ
            (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
            (NatBulkSuperPolynomialAlgebra ℂ d) e1)) := by
      intro i k a b haGB haℬ hbGB hbℬ
      have haD : D j (e1 ⊗ₜ[ℂ] a) ∈ data.grading (i + ((d j : ℤ) - 2)) := by
        simpa only [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply]
          using haℬ
      have hbD : D j (e1 ⊗ₜ[ℂ] b) ∈ data.grading (k + ((d j : ℤ) - 2)) := by
        simpa only [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply]
          using hbℬ
      have haP : e1 ⊗ₜ[ℂ] a ∈ data.grading i := by
        have hmem := htensor_mem_data he1_GSM0 haGB
        simpa using hmem
      have hbP : e1 ⊗ₜ[ℂ] b ∈ data.grading k := by
        have hmem := htensor_mem_data he1_GSM0 hbGB
        simpa using hmem
      have htwist : (if Odd (d j) then
            TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) (e1 ⊗ₜ[ℂ] a)
          else e1 ⊗ₜ[ℂ] a) ∈ data.grading i := by
        by_cases hodd : Odd (d j)
        · rw [if_pos hodd]
          have hmap : TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d)
              (e1 ⊗ₜ[ℂ] a) =
              LinearMap.lTensor _ (natBulkSuperParityMap ℂ d) (e1 ⊗ₜ[ℂ] a) := rfl
          rw [hmap]
          exact coneBulkParityLTensor_preservesGrading_general ℂ K GS C degC wt d data i
            _ haP
        · rw [if_neg hodd]
          exact haP
      have hfact : e1 ⊗ₜ[ℂ] (a * b) = (e1 ⊗ₜ[ℂ] a) * (e1 ⊗ₜ[ℂ] b) := by
        simp [he1, Algebra.TensorProduct.tmul_mul_tmul]
      have ht1 : D j (e1 ⊗ₜ[ℂ] a) * (e1 ⊗ₜ[ℂ] b) ∈
          data.grading ((i + k) + ((d j : ℤ) - 2)) := by
        have hmem := hmul_mem_data haD hbP
        have eidx : (i + ((d j : ℤ) - 2)) + k = (i + k) + ((d j : ℤ) - 2) := by ring
        rwa [eidx] at hmem
      have ht2 : (if Odd (d j) then
              TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d) (e1 ⊗ₜ[ℂ] a)
            else e1 ⊗ₜ[ℂ] a) * D j (e1 ⊗ₜ[ℂ] b) ∈
          data.grading ((i + k) + ((d j : ℤ) - 2)) := by
        have hmem := hmul_mem_data htwist hbD
        have eidx : i + (k + ((d j : ℤ) - 2)) = (i + k) + ((d j : ℤ) - 2) := by ring
        rwa [eidx] at hmem
      simp only [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply]
      rw [hfact, hprod j _ _]
      exact add_mem ht1 ht2
    have hSℬ : Set.range (natBulkGenerator ℂ d) ⊆
        ↑(⨆ i, GB.piece i ⊓ (data.grading (i + ((d j : ℤ) - 2))).comap
          ((D j).comp (TensorProduct.mk ℂ
            (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
            (NatBulkSuperPolynomialAlgebra ℂ d) e1))) := by
      intro y hy
      obtain ⟨l, rfl⟩ := hy
      apply Submodule.mem_iSup_of_mem (2 - (d l : ℤ))
      refine ⟨hgenGB l, ?_⟩
      show D j (e1 ⊗ₜ[ℂ] natBulkGenerator ℂ d l) ∈
        data.grading ((2 - (d l : ℤ)) + ((d j : ℤ) - 2))
      rw [he1, hgen j l]
      by_cases h : j = l
      · rw [if_pos h]
        have eidx : (2 - (d l : ℤ)) + ((d j : ℤ) - 2) = 0 := by
          rw [h]
          ring
        rw [eidx]
        exact h1P_data0
      · rw [if_neg h]
        exact Submodule.zero_mem _
    intro v b hb
    have hle := TauCeti.GradedAlgebra.grade_le_of_adjoin_eq_top GB.piece
      (ℬ := fun w => (data.grading (w + ((d j : ℤ) - 2))).comap
        ((D j).comp (TensorProduct.mk ℂ
          (TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
          (NatBulkSuperPolynomialAlgebra ℂ d) e1)))
      h1ℬ hmulℬ hadjoinGB hSℬ v
    have hbℬ := hle hb
    simpa only [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.mk_apply]
      using hbℬ
  -- Factor a pure tensor through the pure bulk derivative.
  have hpar1 : natBulkSuperParityMap ℂ d
      (1 : NatBulkSuperPolynomialAlgebra ℂ d) = 1 := by
    have h1 : (1 : NatBulkSuperPolynomialAlgebra ℂ d) =
        (1 : MvPolynomial {a : {a : ℕ // 0 < a} // Even (d a)} ℂ) ⊗ₜ[ℂ]
          (1 : ExteriorAlgebra ℂ ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℂ)) :=
      Algebra.TensorProduct.one_def.symm
    rw [h1, natBulkSuperParityMap_tmul, map_one]
  have htwist_first : ∀ (sm : TensorProduct ℂ K (AddMonoidAlgebra ℂ C)),
      (if Odd (d j) then
        TensorProduct.map LinearMap.id (natBulkSuperParityMap ℂ d)
          (sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) else
        sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) =
        sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d) := by
    intro sm
    by_cases hodd : Odd (d j)
    · simp only [if_pos hodd]
      rw [TensorProduct.map_tmul, LinearMap.id_apply, hpar1]
    · simp only [if_neg hodd]
  have hD_tmul : ∀ (sm : TensorProduct ℂ K (AddMonoidAlgebra ℂ C))
      (b : NatBulkSuperPolynomialAlgebra ℂ d),
      D j (sm ⊗ₜ[ℂ] b) = (sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) *
        D j (e1 ⊗ₜ[ℂ] b) := by
    intro sm b
    have hfact : (sm ⊗ₜ[ℂ] b) =
        (sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d)) * (e1 ⊗ₜ[ℂ] b) := by
      rw [he1, Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.one_def,
        mul_one, one_mul]
    simp only [hfact, hprod j _ _, hkill j sm, htwist_first sm, zero_mul, zero_add]
  -- Conclude by the tensor-product description of the degree-`u` piece.
  have hxpiece : x ∈ Gtot.piece u := by
    rw [← hdata_piece u]
    exact hx
  refine GSM.tensorProduct_piece_le_of_add_eq GB
    (C := (data.grading (u + ((d j : ℤ) - 2))).comap (D j)) ?_ hxpiece
  intro u1 v huv sm hsm b hb
  simp only [Submodule.mem_comap]
  rw [hD_tmul sm b]
  have hsm1 : sm ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d) ∈ data.grading u1 := by
    have hmem := htensor_mem_data hsm honeB
    simpa using hmem
  have hmem := hmul_mem_data hsm1 (hpure v b hb)
  have eidx : u1 + (v + ((d j : ℤ) - 2)) = u + ((d j : ℤ) - 2) := by
    rw [← huv]
    ring
  rwa [eidx] at hmem

end HodgeAtoms
