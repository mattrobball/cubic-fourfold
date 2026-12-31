module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCoeff_stage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- The coefficient family of a homogeneous element of the graded Novikov and
bulk completion at a fixed bulk monomial: coefficients lie in the expected
grading piece and only finitely many are nonzero below any energy cutoff. -/
theorem gradedNovikovBulkCoeff_family (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) :
    let eB : BulkPoly[R, d] ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) :=
      (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
    let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
        ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
          BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
      TensorProduct.congr (LinearEquiv.refl R _)
        ((BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv)
    ∀ (mb : BulkIndex[d]) (w : ℤ) (y : gradedNovikovBulkCompletion R H GH M degM wt d)
      (_hy : y ∈ NativeFilteredGradedModuleCompletion.piece
        (gradedNovikovBulkGrading R H GH M degM d).piece
        (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
        (fun _ _ hmn => Submodule.map_mono
          (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w),
      (∀ q, gradedNovikovBulkCoeff R H GH M degM wt d q mb y ∈
        GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) ∧
      (∀ C : ℝ, {q : M | gradedNovikovBulkCoeff R H GH M degM wt d q mb y ≠ 0 ∧
        wt q < C}.Finite) := by
  classical
  intro eB eP mb w y hy
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) :
        Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
    ⟨fun w => ⨆ par : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, par),
     (BlowupCoefficientRings.superPolyBulkFiltration R d).2.1⟩
  let P := (H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]
  let G := gradedNovikovBulkGrading R H GH M degM d
  let FF := gradedNovikovBulkFiltration R H M wt d
  have hcoeff_tmul : ∀ (q : M) (mb' : BulkIndex[d]) (h₀ : H) (m : AddMonoidAlgebra R M)
      (b : BulkPoly[R, d]),
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb'
          ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb') • ((m.coeff q) • h₀) := by
    intro q mb' h₀ m b
    change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
      ((h₀ ⊗ₜ[R] m.coeff q) ⊗ₜ[R] (B.repr b mb'))) = _
    rw [TensorProduct.rid_tmul, map_smul, TensorProduct.rid_tmul]
  have hGB_deg : ∀ (w₃ : ℤ) (b : BulkPoly[R, d]) (mb' : BulkIndex[d]),
      b ∈ GB.piece w₃ → B.repr b mb' ≠ 0 →
      (CountableSuperPolynomialAlgebra.monomialBidegree d mb').1 = w₃ := by
    intro w₃ b mb' hb hne
    have hb' : b ∈ Submodule.span R (B '' {m | (CountableSuperPolynomialAlgebra.monomialBidegree d m).1 = w₃}) := by
      have hle : GB.piece w₃ ≤ Submodule.span R (B '' {m | (CountableSuperPolynomialAlgebra.monomialBidegree d m).1 = w₃}) := by
        refine iSup_le fun par => Submodule.span_le.mpr ?_
        rintro _ ⟨m, hm, rfl⟩
        exact Submodule.subset_span ⟨m, congrArg Prod.fst hm, rfl⟩
      exact hle hb
    by_contra hdeg
    apply hne
    refine Submodule.span_induction (p := fun y _ => B.repr y mb' = 0) ?_ ?_ ?_ ?_ hb'
    · rintro _ ⟨m, hm, rfl⟩
      rw [B.repr_self, Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hdeg hm
    · simp
    · intro x₁ x₂ _ _ h₁ h₂; rw [map_add, Finsupp.add_apply, h₁, h₂, add_zero]
    · intro c x _ hx; rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
  have hcoeff_deg : ∀ (w : ℤ) (q : M) (mb' : BulkIndex[d])
      (u : (H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))),
      u ∈ G.piece w →
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' (eP.symm u) ∈
        GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb').1) := by
    intro w q mb' u hu
    have heB : eB = (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv := rfl
    have hGB : GB = natConeBulkSuperGrading R d := by
      apply TauCeti.InternalGrading.ext
      intro k
      exact (natConeBulkSuperGrading_piece R d k).symm
    have hG : G = (GH.tensorProduct GM).tensorProduct (GB.map eB) := by
      dsimp only [G, gradedNovikovBulkGrading]
      rw [hGB, heB]
      rfl
    rw [hG] at hu
    refine (GH.tensorProduct GM).tensorProduct_piece_le_of_add_eq (GB.map eB)
      (C := (GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb').1)).comap
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb').comp
          eP.symm.toLinearMap))
      (fun w₁₂ w₃ hw₁₂₃ sm hsm b' hb' => ?_) hu
    rw [TauCeti.InternalGrading.map_piece] at hb'
    rcases hb' with ⟨b, hb, rfl⟩
    refine GH.tensorProduct_piece_le_of_add_eq GM
      (C := ((GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb').1)).comap
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb').comp
          eP.symm.toLinearMap)).comap
        ((TensorProduct.mk R (H ⊗[R] AddMonoidAlgebra R M)
          (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)))).flip (eB b)))
      (fun w₁ w₂ hw₁₂ h₀ hh₀ m hm => ?_) hsm
    simp only [Submodule.mem_comap, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have heP_tmul : eP.symm ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] eB b) = (h₀ ⊗ₜ[R] m) ⊗ₜ[R] b := by
      simp [eP, eB]
    rw [heP_tmul, hcoeff_tmul]
    by_cases hmq : m.coeff q = 0
    · rw [hmq, zero_smul, smul_zero]; exact (GH.piece _).zero_mem
    · by_cases hbm : B.repr b mb' = 0
      · rw [hbm, zero_smul]; exact (GH.piece _).zero_mem
      · have hqdeg : degM q = w₂ := hm q (Finsupp.mem_support_iff.mpr hmq)
        have hbdeg : (CountableSuperPolynomialAlgebra.monomialBidegree d mb').1 = w₃ :=
          hGB_deg w₃ b mb' hb hbm
        have hw1 : w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb').1 = w₁ := by
          omega
        rw [hw1]
        exact (GH.piece w₁).smul_mem _ ((GH.piece w₁).smul_mem _ hh₀)
  have hexpand_add : ∀ {p₁ p₂ : P} {SM₁ SM₂ : Finset M} {SB₁ SB₂ : Finset BulkIndex[d]},
      (∀ q mb', (q ∉ SM₁ ∨ mb' ∉ SB₁) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p₁ = 0) →
      p₁ = ∑ q ∈ SM₁, ∑ mb' ∈ SB₁,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p₁ ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb') →
      (∀ q mb', (q ∉ SM₂ ∨ mb' ∉ SB₂) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p₂ = 0) →
      p₂ = ∑ q ∈ SM₂, ∑ mb' ∈ SB₂,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p₂ ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb') →
      (∀ q mb', (q ∉ SM₁ ∪ SM₂ ∨ mb' ∉ SB₁ ∪ SB₂) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' (p₁ + p₂) = 0) ∧
      p₁ + p₂ = ∑ q ∈ SM₁ ∪ SM₂, ∑ mb' ∈ SB₁ ∪ SB₂,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' (p₁ + p₂) ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb') := by
    intro p₁ p₂ SM₁ SM₂ SB₁ SB₂ h0₁ heq₁ h0₂ heq₂
    have hlift : ∀ {p : P} {SM SM' : Finset M} {SB SB' : Finset BulkIndex[d]},
        SM ⊆ SM' → SB ⊆ SB' →
        (∀ q mb', (q ∉ SM ∨ mb' ∉ SB) →
          BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p = 0) →
        p = ∑ q ∈ SM, ∑ mb' ∈ SB,
          ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p ⊗ₜ[R]
            AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb') →
        ∑ q ∈ SM', ∑ mb' ∈ SB',
          ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p ⊗ₜ[R]
            AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb') = p := by
      intro p SM SM' SB SB' hSM hSB h0 heq
      conv_rhs => rw [heq]
      symm
      refine (Finset.sum_subset (s₂ := SM') hSM fun q _ hq =>
        Finset.sum_eq_zero fun mb' _ => by
          rw [h0 q mb' (Or.inl hq), TensorProduct.zero_tmul, TensorProduct.zero_tmul]).trans ?_
      refine Finset.sum_congr rfl fun q _ =>
        Finset.sum_subset (s₂ := SB') hSB fun mb' _ hmb' => by
          rw [h0 q mb' (Or.inr hmb'), TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    refine ⟨?_, ?_⟩
    · intro q mb' hnot
      rw [map_add,
        h0₁ q mb' (hnot.imp (fun h h1 => h (Finset.mem_union_left _ h1))
          (fun h h1 => h (Finset.mem_union_left _ h1))),
        h0₂ q mb' (hnot.imp (fun h h1 => h (Finset.mem_union_right _ h1))
          (fun h h1 => h (Finset.mem_union_right _ h1))),
        add_zero]
    · simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [hlift Finset.subset_union_left Finset.subset_union_left h0₁ heq₁,
        hlift Finset.subset_union_right Finset.subset_union_right h0₂ heq₂]
  have hexpand : ∀ p : P, ∃ (S_M : Finset M) (S_B : Finset BulkIndex[d]),
      (∀ q mb', (q ∉ S_M ∨ mb' ∉ S_B) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p = 0) ∧
      p = ∑ q ∈ S_M, ∑ mb' ∈ S_B,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb' p ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb') := by
    intro p
    induction p using TensorProduct.inductionOn with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨SM₁, SB₁, h0₁, heq₁⟩ := ih₁
      obtain ⟨SM₂, SB₂, h0₂, heq₂⟩ := ih₂
      exact ⟨SM₁ ∪ SM₂, SB₁ ∪ SB₂, hexpand_add h0₁ heq₁ h0₂ heq₂⟩
    | tmul sm b =>
      induction sm using TensorProduct.inductionOn with
      | add sm₁ sm₂ ih₁ ih₂ =>
        obtain ⟨SM₁, SB₁, h0₁, heq₁⟩ := ih₁
        obtain ⟨SM₂, SB₂, h0₂, heq₂⟩ := ih₂
        rw [TensorProduct.add_tmul]
        exact ⟨SM₁ ∪ SM₂, SB₁ ∪ SB₂, hexpand_add h0₁ heq₁ h0₂ heq₂⟩
      | tmul h₀ m =>
        let fm : M →₀ R := AddMonoidAlgebra.coeffLinearEquiv R m
        refine ⟨fm.support, (B.repr b).support, ?_, ?_⟩
        · intro q mb' hnot
          rw [hcoeff_tmul]
          rcases hnot with hq | hmb'
          · have hmq : m.coeff q = 0 := Finsupp.notMem_support_iff.mp hq
            rw [hmq, zero_smul, smul_zero]
          · rw [Finsupp.notMem_support_iff.mp hmb', zero_smul]
        · have hm_eq : m = ∑ q ∈ fm.support, m.coeff q • AddMonoidAlgebra.single q (1 : R) := by
            apply (AddMonoidAlgebra.coeffLinearEquiv R).injective
            rw [map_sum]
            calc fm = ∑ q ∈ fm.support, Finsupp.single q (fm q) := by
                  simpa [Finsupp.sum] using (Finsupp.sum_single fm).symm
              _ = ∑ q ∈ fm.support,
                    AddMonoidAlgebra.coeffLinearEquiv R (m.coeff q • AddMonoidAlgebra.single q (1 : R)) := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [map_smul]
                  ext q'
                  change (Finsupp.single q (fm q)) q' =
                    m.coeff q * (Finsupp.single q (1 : R)) q'
                  by_cases hqq' : q = q'
                  · subst hqq'; rw [Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]; rfl
                  · rw [Finsupp.single_eq_of_ne (Ne.symm hqq'), Finsupp.single_eq_of_ne (Ne.symm hqq'), mul_zero]
          have hb_eq : b = ∑ mb' ∈ (B.repr b).support, (B.repr b mb') • B mb' := by
            simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr b).symm
          conv_lhs =>
            rw [hm_eq, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
            arg 2
            ext q
            rw [hb_eq, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun mb' _ => ?_
          rw [hcoeff_tmul]
          simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hSurv_ker : ∀ (n : ℕ) (q : M) (mb' : BulkIndex[d]),
      wt q < ((n + 1 : ℕ) : ℝ) →
      ((∀ a : EvenIdx[d], (a.1.1 ≤ n + 1 → mb'.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb'.1 a = 0)) ∧
       (∀ a ∈ mb'.2, a.1.1 ≤ n + 1 ∧ 0 < n)) →
      FF n ≤ LinearMap.ker (BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb') := by
    intro n q mb' hwt hsurv
    dsimp only [FF, gradedNovikovBulkFiltration]
    rw [Submodule.span_le]
    rintro _ ⟨h₀, m, b, rfl, hm | hb⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hmq : m.coeff q = 0 := by
        by_contra hne
        have hge : ((n + 1 : ℕ) : ℝ) ≤ wt q :=
          AddMonoidAlgebra.mem_supported.mp hm (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
        linarith
      change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
        ((h₀ ⊗ₜ[R] m.coeff q) ⊗ₜ[R] _)) = 0
      rw [hmq, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hJB_iff := (BlowupCoefficientRings.superPolyBulkFiltration R d).2.2.2.2.2.2.2.2
      have hb0 := (hJB_iff n b).mp hb mb' hsurv
      change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
        ((h₀ ⊗ₜ[R] _) ⊗ₜ[R] (B.repr b mb'))) = 0
      rw [hb0, TensorProduct.tmul_zero, map_zero, map_zero]
  have hhom : ∀ {K₀ : Type} [AddCommGroup K₀] [Module R K₀] (G₀ : ℤ → Submodule R K₀)
      (F₀ : ℕ → Submodule R K₀) (hF₀ : Antitone F₀) (w0 : ℤ)
      (y0 : NativeFilteredGradedModuleCompletion.completion G₀ F₀ hF₀),
      y0 ∈ NativeFilteredGradedModuleCompletion.piece G₀ F₀ hF₀ w0 →
      NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y0 =
        DirectSum.lof R ℤ _ w0 (NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y0 w0) := by
    intro K₀ _ _ G₀ F₀ hF₀ w0 y0 hy0
    apply DFinsupp.ext
    intro v
    by_cases hv : v = w0
    · subst hv
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w0 v _ hv]
      apply Limits.Concrete.limit_ext
      intro n
      have h0 := (NativeFilteredGradedModuleCompletion.mem_piece_iff G₀ F₀ hF₀ w0 y0).1 hy0 v
        n.unop hv
      rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π] at h0
      rw [map_zero]
      exact h0
  have hcoeff_rep : ∀ (q : M) (u : (gradedNovikovBulkGrading R H GH M degM d).piece w),
      Submodule.Quotient.mk u =
        NativeFilteredGradedModuleCompletion.proj (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w
          (max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)) y →
      gradedNovikovBulkCoeff R H GH M degM wt d q mb y =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm u.1) := by
    intro q u hu
    exact gradedNovikovBulkCoeff_of_stage_le R H GH M degM wt d q mb w y hy _ le_rfl u hu

  have hcompat_terms : ∀ (q : M) (N : ℕ)
      (hN : max (Nat.floor (max 0 (wt q)))
        (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) ≤ N)
      (uN : (gradedNovikovBulkGrading R H GH M degM d).piece w) (huN : Submodule.Quotient.mk uN =
        NativeFilteredGradedModuleCompletion.proj (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w
          (max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)) y)
      (u : (gradedNovikovBulkGrading R H GH M degM d).piece w) (hu : Submodule.Quotient.mk u =
        NativeFilteredGradedModuleCompletion.proj (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w N y),
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm u.1) =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm uN.1) := by
    intro q N hN uN huN u hu
    have hcompat : ∀ {F' : Opposite ℕ ⥤ ModuleCat R} (a : ↥(Limits.limit F'))
        {m k : ℕ} (hkm : k ≤ m),
        (F'.map (homOfLE hkm).op).hom ((Limits.limit.π F' (Opposite.op m)).hom a) =
          (Limits.limit.π F' (Opposite.op k)).hom a := by
      intro F' a m k hkm
      exact congrArg (fun φ => φ.hom a) (Limits.limit.w F' (homOfLE hkm).op)
    have huNπ : Submodule.Quotient.mk uN =
        (Limits.limit.π (NativeFilteredGradedModuleCompletion.tower (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w)
          (Opposite.op (max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)))).hom
          ((NativeFilteredGradedModuleCompletion.equiv (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) y) w) := by
      rw [huN]
      exact (NativeFilteredGradedModuleCompletion.proj_eq_limit_π (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w _ y)
    have huπ : Submodule.Quotient.mk u =
        (Limits.limit.π (NativeFilteredGradedModuleCompletion.tower (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w)
          (Opposite.op N)).hom
          ((NativeFilteredGradedModuleCompletion.equiv (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) y) w) := by
      rw [hu]
      exact (NativeFilteredGradedModuleCompletion.proj_eq_limit_π (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w _ y)
    have hrel := hcompat ((NativeFilteredGradedModuleCompletion.equiv (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) y) w) hN
    rw [← huNπ, ← huπ] at hrel
    dsimp only [NativeFilteredGradedModuleCompletion.tower, ModuleCat.hom_ofHom] at hrel
    have hrel2 : Submodule.Quotient.mk u = Submodule.Quotient.mk uN := hrel
    rw [Submodule.Quotient.eq] at hrel2
    have hrel := hrel2
    rcases hrel with ⟨yy, hyy, hyEq⟩
    simp only [Submodule.coe_subtype, Submodule.coe_sub] at hyEq
    have hrel' : eP.symm u.1 - eP.symm uN.1 ∈ FF
        (max (Nat.floor (max 0 (wt q)))
          (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)) := by
      rw [← map_sub, ← hyEq, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact hyy
    have hwtN : wt q < ((max (Nat.floor (max 0 (wt q)))
          (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) + 1 : ℕ) : ℝ) := by
      have hlt : wt q < ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) := by
        calc wt q ≤ max 0 (wt q) := le_max_right _ _
          _ < (Nat.floor (max 0 (wt q)) : ℝ) + 1 := Nat.lt_floor_add_one _
          _ = ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hle : ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) ≤
          ((max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1
      linarith
    have hsurvN :
        (∀ a : EvenIdx[d], (a.1.1 ≤ max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) + 1 →
            mb.1 a < max (Nat.floor (max 0 (wt q)))
              (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) + 1) ∧
          (max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) + 1 < a.1.1 →
            mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) + 1 ∧
          0 < max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)) := by
      constructor
      · intro a
        constructor
        · intro _
          by_cases h0 : mb.1 a = 0
          · omega
          · have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
            have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
              Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
            have hleN : mb.1 a ≤ max (Nat.floor (max 0 (wt q)))
                (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) :=
              le_trans (le_trans (le_max_right _ _) hle)
                (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
            omega
        · intro hgt
          by_contra h0
          have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
          have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
            Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
          have hleN : a.1.1 ≤ max (Nat.floor (max 0 (wt q)))
              (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) :=
            le_trans (le_trans (le_max_left _ _) hle)
              (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
          omega
      · intro a ha
        have hle : a.1.1 ≤ mb.2.sup fun a => a.1.1 := Finset.le_sup (f := fun a => a.1.1) ha
        have hleN : a.1.1 ≤ max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) :=
          le_trans hle
            (le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) (le_max_right _ _))
        have hpos : 0 < max (Nat.floor (max 0 (wt q)))
            (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) :=
          lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
        exact ⟨by omega, hpos⟩
    have hker0 : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm u.1 - eP.symm uN.1) = 0 :=
      hSurv_ker _ q mb hwtN hsurvN hrel'
    rw [map_sub] at hker0
    exact sub_eq_zero.mp hker0
  have hfinM : ∀ C : ℝ, {q : M | gradedNovikovBulkCoeff R H GH M degM wt d q mb y ≠ 0 ∧
      wt q < C}.Finite := by
    intro C
    obtain ⟨uC, huC⟩ := Submodule.Quotient.mk_surjective _
      (NativeFilteredGradedModuleCompletion.proj (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w
        (max (Nat.floor (max 0 C))
          (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)) y)
    obtain ⟨SM, SB, h0SM, _⟩ := hexpand (eP.symm uC.1)
    refine (Finset.finite_toSet SM).subset ?_
    intro q hq
    by_contra hqSM
    have hqSM' : q ∉ SM := by
      simpa using hqSM
    obtain ⟨u0, hu0⟩ := Submodule.Quotient.mk_surjective _
      (NativeFilteredGradedModuleCompletion.proj (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => by
      exact Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w
        (max (Nat.floor (max 0 (wt q)))
          (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)) y)
    have hNle : max (Nat.floor (max 0 (wt q)))
          (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) ≤
        max (Nat.floor (max 0 C))
          (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) := by
      refine max_le_max ?_ le_rfl
      exact Nat.floor_mono (max_le_max le_rfl hq.2.le)
    have hcoeff0 : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm uC.1) = 0 :=
      h0SM q mb (Or.inl hqSM')
    have hcoeff_eq : gradedNovikovBulkCoeff R H GH M degM wt d q mb y =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm uC.1) := by
      rw [hcoeff_rep q u0 hu0]
      exact (hcompat_terms q _ hNle u0 hu0 uC huC).symm
    exact hq.1 (by rw [hcoeff_eq, hcoeff0])
  refine ⟨fun q => ?_, fun C => hfinM C⟩
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
    (NativeFilteredGradedModuleCompletion.proj GS FS hFS w
      (max (Nat.floor (max 0 (wt q)))
        (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)) y)
  rw [hcoeff_rep q u hu]
  exact hcoeff_deg w q mb u.1 u.2

end HodgeAtoms
