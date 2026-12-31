module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))







/-- Elements of the graded Novikov and bulk completion are determined by their coefficients at all
Novikov degrees and bulk monomials. -/
theorem gradedNovikovBulkCoeff_ext (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    {x y : gradedNovikovBulkCompletion R H GH M degM wt d}
    (h : ∀ (q : M) (mb : BulkIndex[d]),
      gradedNovikovBulkCoeff R H GH M degM wt d q mb x =
      gradedNovikovBulkCoeff R H GH M degM wt d q mb y) :
    x = y := by
  classical
  -- Reduce to showing an element with all coefficients zero is zero.
  suffices hzero : ∀ z : gradedNovikovBulkCompletion R H GH M degM wt d,
      (∀ (q : M) (mb : BulkIndex[d]), gradedNovikovBulkCoeff R H GH M degM wt d q mb z = 0) →
      z = 0 by
    have hxy := hzero (x - y) fun q mb => by
      rw [map_sub, h q mb, sub_self]
    exact sub_eq_zero.mp hxy
  intro z hz
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
    ⟨fun w => ⨆ par : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, par),
     (BlowupCoefficientRings.superPolyBulkFiltration R d).2.1⟩
  let eB : BulkPoly[R, d] ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) :=
    (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) eB
  let P := (H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]
  let G := gradedNovikovBulkGrading R H GH M degM d
  let F := gradedNovikovBulkFiltration R H M wt d
  have hSurv_ker : ∀ (n : ℕ) (q : M) (mb : BulkIndex[d]),
      wt q < ((n + 1 : ℕ) : ℝ) →
      ((∀ a : EvenIdx[d], (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
       (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)) →
      F n ≤ LinearMap.ker (BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb) := by
    intro n q mb hwt hsurv
    dsimp only [F, gradedNovikovBulkFiltration]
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
      have hb0 := (hJB_iff n b).mp hb mb hsurv
      change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
        ((h₀ ⊗ₜ[R] _) ⊗ₜ[R] (B.repr b mb))) = 0
      rw [hb0, TensorProduct.tmul_zero, map_zero, map_zero]
  -- Pure tensor evaluation of coneTensorCoefficient.
  have hcoeff_tmul : ∀ (q : M) (mb : BulkIndex[d]) (h₀ : H) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]),
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb) • ((m.coeff q) • h₀) := by
    intro q mb h₀ m b
    change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
      ((h₀ ⊗ₜ[R] m.coeff q) ⊗ₜ[R] (B.repr b mb))) = _
    rw [TensorProduct.rid_tmul, map_smul, TensorProduct.rid_tmul]
  -- Degree preservation of coneTensorCoefficient.
  have hGB_deg : ∀ (w₃ : ℤ) (b : BulkPoly[R, d]) (mb : BulkIndex[d]),
      b ∈ GB.piece w₃ → B.repr b mb ≠ 0 →
      (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w₃ := by
    intro w₃ b mb hb hne
    have hb' : b ∈ Submodule.span R (B '' {m | (CountableSuperPolynomialAlgebra.monomialBidegree d m).1 = w₃}) := by
      have hle : GB.piece w₃ ≤ Submodule.span R (B '' {m | (CountableSuperPolynomialAlgebra.monomialBidegree d m).1 = w₃}) := by
        refine iSup_le fun par => Submodule.span_le.mpr ?_
        rintro _ ⟨m, hm, rfl⟩
        exact Submodule.subset_span ⟨m, congrArg Prod.fst hm, rfl⟩
      exact hle hb
    by_contra hdeg
    apply hne
    refine Submodule.span_induction (p := fun y _ => B.repr y mb = 0) ?_ ?_ ?_ ?_ hb'
    · rintro _ ⟨m, hm, rfl⟩
      rw [B.repr_self, Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hdeg hm
    · simp
    · intro x₁ x₂ _ _ h₁ h₂; rw [map_add, Finsupp.add_apply, h₁, h₂, add_zero]
    · intro c x _ hx; rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
  have hcoeff_deg : ∀ (w : ℤ) (q : M) (mb : BulkIndex[d])
      (u : (H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))),
      u ∈ G.piece w →
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (eP.symm u) ∈
        GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
    intro w q mb u hu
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
      (C := (GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).comap
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb).comp
          eP.symm.toLinearMap))
      (fun w₁₂ w₃ hw₁₂₃ sm hsm b' hb' => ?_) hu
    rw [TauCeti.InternalGrading.map_piece] at hb'
    rcases hb' with ⟨b, hb, rfl⟩
    refine GH.tensorProduct_piece_le_of_add_eq GM
      (C := ((GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).comap
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb).comp
          eP.symm.toLinearMap)).comap
        ((TensorProduct.mk R (H ⊗[R] AddMonoidAlgebra R M)
          (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)))).flip (eB b)))
      (fun w₁ w₂ hw₁₂ h₀ hh₀ m hm => ?_) hsm
    simp only [Submodule.mem_comap, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have heP_tmul : eP.symm ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] eB b) = (h₀ ⊗ₜ[R] m) ⊗ₜ[R] b := by
      simp [eP]
    rw [heP_tmul, hcoeff_tmul]
    by_cases hmq : m.coeff q = 0
    · rw [hmq, zero_smul, smul_zero]; exact (GH.piece _).zero_mem
    · by_cases hbm : B.repr b mb = 0
      · rw [hbm, zero_smul]; exact (GH.piece _).zero_mem
      · have hqdeg : degM q = w₂ := hm q (Finsupp.mem_support_iff.mpr hmq)
        have hbdeg : (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w₃ :=
          hGB_deg w₃ b mb hb hbm
        have hw1 : w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w₁ := by
          omega
        rw [hw1]
        exact (GH.piece w₁).smul_mem _ ((GH.piece w₁).smul_mem _ hh₀)
  -- Expansion of any element of P in terms of coneTensorCoefficient.
  have hexpand_add : ∀ {p₁ p₂ : P} {SM₁ SM₂ : Finset M} {SB₁ SB₂ : Finset BulkIndex[d]},
      (∀ q mb, (q ∉ SM₁ ∨ mb ∉ SB₁) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p₁ = 0) →
      p₁ = ∑ q ∈ SM₁, ∑ mb ∈ SB₁,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p₁ ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) →
      (∀ q mb, (q ∉ SM₂ ∨ mb ∉ SB₂) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p₂ = 0) →
      p₂ = ∑ q ∈ SM₂, ∑ mb ∈ SB₂,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p₂ ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) →
      (∀ q mb, (q ∉ SM₁ ∪ SM₂ ∨ mb ∉ SB₁ ∪ SB₂) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (p₁ + p₂) = 0) ∧
      p₁ + p₂ = ∑ q ∈ SM₁ ∪ SM₂, ∑ mb ∈ SB₁ ∪ SB₂,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (p₁ + p₂) ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) := by
    intro p₁ p₂ SM₁ SM₂ SB₁ SB₂ h0₁ heq₁ h0₂ heq₂
    have hlift : ∀ {p : P} {SM SM' : Finset M} {SB SB' : Finset BulkIndex[d]},
        SM ⊆ SM' → SB ⊆ SB' →
        (∀ q mb, (q ∉ SM ∨ mb ∉ SB) →
          BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p = 0) →
        p = ∑ q ∈ SM, ∑ mb ∈ SB,
          ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p ⊗ₜ[R]
            AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) →
        ∑ q ∈ SM', ∑ mb ∈ SB',
          ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p ⊗ₜ[R]
            AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) = p := by
      intro p SM SM' SB SB' hSM hSB h0 heq
      conv_rhs => rw [heq]
      symm
      refine (Finset.sum_subset (s₂ := SM') hSM fun q _ hq =>
        Finset.sum_eq_zero fun mb _ => by
          rw [h0 q mb (Or.inl hq), TensorProduct.zero_tmul, TensorProduct.zero_tmul]).trans ?_
      refine Finset.sum_congr rfl fun q _ =>
        Finset.sum_subset (s₂ := SB') hSB fun mb _ hmb => by
          rw [h0 q mb (Or.inr hmb), TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    refine ⟨?_, ?_⟩
    · intro q mb hnot
      rw [map_add,
        h0₁ q mb (hnot.imp (fun h h1 => h (Finset.mem_union_left _ h1))
          (fun h h1 => h (Finset.mem_union_left _ h1))),
        h0₂ q mb (hnot.imp (fun h h1 => h (Finset.mem_union_right _ h1))
          (fun h h1 => h (Finset.mem_union_right _ h1))),
        add_zero]
    · simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [hlift Finset.subset_union_left Finset.subset_union_left h0₁ heq₁,
        hlift Finset.subset_union_right Finset.subset_union_right h0₂ heq₂]
  have hexpand : ∀ p : P, ∃ (S_M : Finset M) (S_B : Finset BulkIndex[d]),
      (∀ q mb, (q ∉ S_M ∨ mb ∉ S_B) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p = 0) ∧
      p = ∑ q ∈ S_M, ∑ mb ∈ S_B,
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p ⊗ₜ[R]
          AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) := by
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
        · intro q mb hnot
          rw [hcoeff_tmul]
          rcases hnot with hq | hmb
          · have hmq : m.coeff q = 0 := Finsupp.notMem_support_iff.mp hq
            rw [hmq, zero_smul, smul_zero]
          · rw [Finsupp.notMem_support_iff.mp hmb, zero_smul]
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
          have hb_eq : b = ∑ mb ∈ (B.repr b).support, (B.repr b mb) • B mb := by
            simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr b).symm
          conv_lhs =>
            rw [hm_eq, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
            arg 2
            ext q
            rw [hb_eq, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun mb _ => ?_
          rw [hcoeff_tmul]
          simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  -- Abstract helper: a DirectSum.toModule whose degree-w summand lands in GH.piece (w - shift)
  -- vanishes on every summand whenever the total sum is zero.
  have hsum_deg_zero : ∀ {A : ℤ → Type} [∀ w, AddCommGroup (A w)] [∀ w, Module R (A w)]
      (g : ∀ w, A w →ₗ[R] H) (v : ⨁ w : ℤ, A w),
      DirectSum.toModule R ℤ H g v = 0 →
      ∀ (shift : ℤ), (∀ w (a : A w), g w a ∈ GH.piece (w - shift)) →
      ∀ w, g w (v w) = 0 := by
    intro A _ _ g v hv shift hg w
    have hv_eq : v = ∑ w' ∈ v.support, DirectSum.lof R ℤ A w' (v w') := by
      ext k
      rw [DirectSum.sum_apply]
      by_cases hk : k ∈ v.support
      · rw [Finset.sum_eq_single k]
        · simp [DirectSum.lof_eq_of]
        · intro w' _ hne; simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w' k _ (Ne.symm hne)]
        · intro hnot; exact absurd hk hnot
      · rw [DFinsupp.notMem_support_iff.mp hk]
        symm
        refine Finset.sum_eq_zero fun w' hw' => ?_
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w' k _ (fun heq => hk (heq ▸ hw'))]
    have hsum : ∑ w' ∈ v.support, g w' (v w') = 0 := by
      have h1 : DirectSum.toModule R ℤ H g v = ∑ w' ∈ v.support, g w' (v w') := by
        conv_lhs => rw [hv_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun w' _ => DirectSum.toModule_lof R w' (v w')
      exact h1.symm.trans hv
    by_cases hw : w ∈ v.support
    · let eGH := LinearEquiv.ofBijective (DirectSum.coeLinearMap GH.piece) GH.isInternal
      have hdecomp : (eGH.symm (∑ w' ∈ v.support, g w' (v w')) (w - shift) : H) = 0 := by
        rw [hsum, map_zero, DirectSum.zero_apply, Submodule.coe_zero]
      rw [map_sum, DirectSum.sum_apply, Submodule.coe_sum] at hdecomp
      have hsymm : ∀ w', eGH.symm (g w' (v w')) =
          DirectSum.of (fun k => ↥(GH.piece k)) (w' - shift) ⟨g w' (v w'), hg w' (v w')⟩ := by
        intro w'
        apply eGH.injective
        rw [eGH.apply_symm_apply]
        exact (DirectSum.coeLinearMap_of GH.piece (w' - shift) ⟨g w' (v w'), hg w' (v w')⟩).symm
      rw [Finset.sum_eq_single w] at hdecomp
      · rw [hsymm w, DirectSum.of_eq_same] at hdecomp
        exact hdecomp
      · intro w' _ hne
        rw [hsymm w', DirectSum.of_eq_of_ne (w' - shift) (w - shift) _ (by omega), Submodule.coe_zero]
      · intro hnot; exact absurd hw hnot
    · rw [DFinsupp.notMem_support_iff.mp hw, map_zero]
  -- Extract degreewise coefficient vanishing from total coefficient vanishing.
  dsimp only [gradedNovikovBulkCompletion, NativeFilteredGradedModuleCompletion.completion] at z ⊢
  let zD := z
  change zD = 0
  have hcomp_zero : ∀ (w : ℤ) (q : M) (mb : BulkIndex[d]),
      let N : ℕ := max (Nat.floor (max 0 (wt q)))
        (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
      ∀ u : G.piece w,
        Submodule.Quotient.mk u =
          (CategoryTheory.Limits.limit.π (C := ModuleCat R) _ (Opposite.op N)).hom (zD w) →
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (eP.symm u.1) = 0 := by
    intro w q mb N u hu
    have hq0 := hz q mb
    unfold gradedNovikovBulkCoeff at hq0
    have hstep := hsum_deg_zero _ zD hq0
      (degM q + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
      (fun w' a => by
        dsimp only [LinearMap.comp_apply]
        obtain ⟨u', hu'⟩ := Submodule.Quotient.mk_surjective _
          ((CategoryTheory.Limits.limit.π (C := ModuleCat R) _ (Opposite.op N)).hom a)
        rw [← hu', sub_add_eq_sub_sub]
        exact hcoeff_deg w' q mb u'.1 u'.2)
      w
    dsimp only [LinearMap.comp_apply] at hstep
    rw [← hu] at hstep
    exact hstep
  -- Show zD w = 0 for every w : ℤ by showing every limit projection vanishes.
  ext w
  rw [DirectSum.zero_apply]
  have hpi_zero : ∀ n : ℕ,
      (CategoryTheory.Limits.limit.π (C := ModuleCat R) _ (Opposite.op n)).hom (zD w) = 0 := by
    intro n
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
      ((CategoryTheory.Limits.limit.π (C := ModuleCat R) _ (Opposite.op n)).hom (zD w))
    rw [← hu]
    rw [Submodule.Quotient.mk_eq_zero]
    change u.1 ∈ (F n).map eP.toLinearMap
    suffices hmem : eP.symm u.1 ∈ F n by
      exact ⟨eP.symm u.1, hmem, eP.apply_symm_apply u.1⟩
    obtain ⟨SM, SB, _, hu_eq⟩ := hexpand (eP.symm u.1)
    rw [hu_eq]
    refine (F n).sum_mem fun q _ => (F n).sum_mem fun mb _ => ?_
    by_cases hwt : ((n + 1 : ℕ) : ℝ) ≤ wt q
    · refine Submodule.subset_span ⟨_, _, _, rfl, Or.inl ?_⟩
      rw [AddMonoidAlgebra.mem_supported]
      intro q' hq'
      have hqeq : q' = q := Finset.mem_singleton.mp (Finsupp.support_single_subset hq')
      simpa [hqeq] using hwt
    · push Not at hwt
      by_cases hsurv :
          (∀ a : EvenIdx[d], (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)
      · -- Show coneTensorCoefficient d q mb (eP.symm u.1) = 0 using compatibility with stage N.
        let N : ℕ := max (Nat.floor (max 0 (wt q)))
          (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
        obtain ⟨uN, huN⟩ := Submodule.Quotient.mk_surjective _
          ((CategoryTheory.Limits.limit.π (C := ModuleCat R) _ (Opposite.op N)).hom (zD w))
        have huN_zero : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (eP.symm uN.1) = 0 :=
          hcomp_zero w q mb uN huN
        have hcompat : ∀ {F' : Opposite ℕ ⥤ ModuleCat R} (a : ↥(CategoryTheory.Limits.limit F'))
            {m k : ℕ} (hkm : k ≤ m),
            (F'.map (homOfLE hkm).op).hom ((CategoryTheory.Limits.limit.π F' (Opposite.op m)).hom a) =
            (CategoryTheory.Limits.limit.π F' (Opposite.op k)).hom a := by
          intro F' a m k hkm
          exact congrArg (fun φ => φ.hom a) (CategoryTheory.Limits.limit.w F' (homOfLE hkm).op)
        have hu_zero : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (eP.symm u.1) = 0 := by
          rcases le_total n N with hnN | hNn
          · have hrel := hcompat (zD w) hnN
            rw [← huN, ← hu] at hrel
            dsimp only [ModuleCat.hom_ofHom] at hrel
            rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.eq] at hrel
            rcases hrel with ⟨y, hy, hyEq⟩
            simp only [Submodule.coe_subtype, Submodule.coe_sub] at hyEq
            have hrel' : eP.symm uN.1 - eP.symm u.1 ∈ F n := by
              rw [← map_sub, ← hyEq, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
              exact hy
            have hker0 : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (eP.symm uN.1 - eP.symm u.1) = 0 :=
              hSurv_ker n q mb hwt hsurv hrel'
            rw [map_sub, huN_zero, zero_sub, neg_eq_zero] at hker0
            exact hker0
          · have hrel := hcompat (zD w) hNn
            rw [← hu, ← huN] at hrel
            dsimp only [ModuleCat.hom_ofHom] at hrel
            rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.eq] at hrel
            rcases hrel with ⟨y, hy, hyEq⟩
            simp only [Submodule.coe_subtype, Submodule.coe_sub] at hyEq
            have hrel' : eP.symm u.1 - eP.symm uN.1 ∈ F N := by
              rw [← map_sub, ← hyEq, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
              exact hy
            have hwtN : wt q < ((N + 1 : ℕ) : ℝ) := by
              have hlt : wt q < ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) := by
                calc wt q ≤ max 0 (wt q) := le_max_right _ _
                  _ < (Nat.floor (max 0 (wt q)) : ℝ) + 1 := Nat.lt_floor_add_one _
                  _ = ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) := by push_cast; rfl
              have hle : ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1
              linarith
            have hsurvN :
                (∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
                (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N) := by
              constructor
              · intro a
                constructor
                · intro _
                  by_cases h0 : mb.1 a = 0
                  · omega
                  · have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
                    have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
                      Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
                    have hleN : mb.1 a ≤ N := le_trans (le_trans (le_max_right _ _) hle)
                      (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
                    omega
                · intro hgt
                  by_contra h0
                  have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
                  have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
                    Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
                  have hleN : a.1.1 ≤ N := le_trans (le_trans (le_max_left _ _) hle)
                    (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
                  omega
              · intro a ha
                have hle : a.1.1 ≤ mb.2.sup fun a => a.1.1 := Finset.le_sup (f := fun a => a.1.1) ha
                have hleN : a.1.1 ≤ N := le_trans hle
                  (le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) (le_max_right _ _))
                have hpos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
                exact ⟨by omega, hpos⟩
            have hker0 : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (eP.symm u.1 - eP.symm uN.1) = 0 :=
              hSurv_ker N q mb hwtN hsurvN hrel'
            rw [map_sub, huN_zero, sub_zero] at hker0
            exact hker0
        rw [hu_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
        exact (F n).zero_mem
      · refine Submodule.subset_span ⟨_, _, _, rfl, Or.inr ?_⟩
        have hJB_iff := (BlowupCoefficientRings.superPolyBulkFiltration R d).2.2.2.2.2.2.2.2
        rw [hJB_iff n (B mb)]
        intro mb' hmb'
        rw [B.repr_self, Finsupp.single_apply, ite_eq_right]
        rintro rfl
        exact hsurv hmb'
  -- Deduce zD w = 0 from vanishing of all limit projections using limit.hom_ext.
  let φ : ModuleCat.of R R ⟶ _ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (zD w))
  have hφ : φ = 0 := by
    apply CategoryTheory.Limits.limit.hom_ext
    rintro ⟨n⟩
    apply ModuleCat.hom_ext
    ext
    simp only [φ, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, one_smul, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
    exact hpi_zero n
  have h1 := congrArg (fun f => f.hom (1 : R)) hφ
  simpa only [φ, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h1



/-- A linear map preserving degrees extends, coefficient by coefficient, to the graded Novikov and
bulk completions. -/
theorem gradedNovikovBulkCoeff_map_exists (R : Type) [CommRing R]
    {H H' : Type} [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H']
    (GH : TauCeti.InternalGrading R H ℤ) (GH' : TauCeti.InternalGrading R H' ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) (f : H →ₗ[R] H')
    (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f) :
    ∃ F : gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
        gradedNovikovBulkCompletion R H' GH' M degM wt d,
      ∀ x q mb, gradedNovikovBulkCoeff R H' GH' M degM wt d q mb (F x) =
        f (gradedNovikovBulkCoeff R H GH M degM wt d q mb x) := by
  classical
  let eB : BulkPoly[R, d] ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) :=
    (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) eB
  let eP' : ((H' ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H' ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) eB
  let g0 : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) →ₗ[R]
      ((H' ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) :=
    TensorProduct.map (TensorProduct.map f LinearMap.id) LinearMap.id
  let g : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)))
      →ₗ[R] ((H' ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.map (TensorProduct.map f LinearMap.id) LinearMap.id
  have hcomm : ∀ y, g (eP y) = eP' (g0 y) := by
    intro y
    have := TensorProduct.ext_threefold (g := g ∘ₗ eP.toLinearMap) (h := eP'.toLinearMap ∘ₗ g0)
      (fun a b c => by simp [g, g0, eP, eP'])
    exact LinearMap.congr_fun this y
  have hG : ∀ (w : ℤ) x, x ∈ (gradedNovikovBulkGrading R H GH M degM d).piece w →
      g x ∈ (gradedNovikovBulkGrading R H' GH' M degM d).piece (w + 0) := by
    intro w x hx
    let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let GB : TauCeti.InternalGrading R
        (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) ℤ :=
      coneBulkSuperGrading R d
    have hf0 : LinearMap.IsHomogeneous f GH.piece GH'.piece 0 := by
      rw [LinearMap.isHomogeneous_def]
      intro p z hz
      rw [add_zero]
      exact hf p hz
    have hg0 : LinearMap.IsHomogeneous g
        ((GH.tensorProduct GM).tensorProduct GB).piece
        ((GH'.tensorProduct GM).tensorProduct GB).piece 0 := by
      simpa only [g, LinearMap.rTensor_def] using (hf0.rTensor GM).rTensor GB
    have hsrc : (gradedNovikovBulkGrading R H GH M degM d).piece =
        ((GH.tensorProduct GM).tensorProduct GB).piece := by
      unfold gradedNovikovBulkGrading
      rfl
    have htar : (gradedNovikovBulkGrading R H' GH' M degM d).piece =
        ((GH'.tensorProduct GM).tensorProduct GB).piece := by
      unfold gradedNovikovBulkGrading
      rfl
    rw [hsrc] at hx
    rw [htar]
    exact hg0.map_mem hx
  have hFF : ∀ (n : ℕ) x, x ∈ (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap →
      g x ∈ (gradedNovikovBulkFiltration R H' M wt d n).map eP'.toLinearMap := by
    rintro n _ ⟨y, hy, rfl⟩
    refine ⟨g0 y, ?_, (hcomm y).symm⟩
    have hle : gradedNovikovBulkFiltration R H M wt d n ≤
        (gradedNovikovBulkFiltration R H' M wt d n).comap g0 := by
      rw [gradedNovikovBulkFiltration, Submodule.span_le]
      rintro _ ⟨h₀, m, b, rfl, hmb⟩
      exact Submodule.subset_span ⟨f h₀, m, b, by simp [g0], hmb⟩
    exact hle hy
  let Φ := NativeFilteredGradedModuleCompletion.map
    (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn))
    (gradedNovikovBulkGrading R H' GH' M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H' M wt d n).map eP'.toLinearMap)
    (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H' M wt d hmn))
    g 0 hG hFF
  have hhom : ∀ {K₀ : Type} [AddCommGroup K₀] [Module R K₀] (G₀ : ℤ → Submodule R K₀)
      (F₀ : ℕ → Submodule R K₀) (hF₀ : Antitone F₀) (w : ℤ)
      (y : NativeFilteredGradedModuleCompletion.completion G₀ F₀ hF₀),
      y ∈ NativeFilteredGradedModuleCompletion.piece G₀ F₀ hF₀ w →
      NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y =
        DirectSum.lof R ℤ _ w (NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y w) := by
    intro K₀ _ _ G₀ F₀ hF₀ w y hy
    apply DFinsupp.ext
    intro v
    by_cases hv : v = w
    · subst hv
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w v _ hv]
      apply Limits.Concrete.limit_ext
      intro n
      have h0 := (NativeFilteredGradedModuleCompletion.mem_piece_iff G₀ F₀ hF₀ w y).1 hy v n.unop hv
      rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π] at h0
      rw [map_zero]
      exact h0
  unfold gradedNovikovBulkCompletion
  refine ⟨Φ, fun x q mb => ?_⟩
  have hx : x ∈ ⨆ w, NativeFilteredGradedModuleCompletion.piece
      (gradedNovikovBulkGrading R H GH M degM d).piece
      (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
      (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w :=
    by
      rw [(NativeFilteredGradedModuleCompletion.piece_isInternal
        (gradedNovikovBulkGrading R H GH M degM d).piece
        (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
        (fun _ _ hmn => Submodule.map_mono
          (gradedNovikovBulkFiltration_antitone R H M wt d hmn))).submodule_iSup_eq_top]
      exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => gradedNovikovBulkCoeff R H' GH' M degM wt d q mb (Φ x) =
      f (gradedNovikovBulkCoeff R H GH M degM wt d q mb x)) hx ?_ ?_ ?_
  · intro w y hy
    have hy' := NativeFilteredGradedModuleCompletion.map_mem_piece
      (gradedNovikovBulkGrading R H GH M degM d).piece
      (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
      (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn))
      (gradedNovikovBulkGrading R H' GH' M degM d).piece
      (fun n => (gradedNovikovBulkFiltration R H' M wt d n).map eP'.toLinearMap)
      (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H' M wt d hmn))
      g 0 hG hFF w y hy
    let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
    let FS : ℕ → Submodule R _ :=
      fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap
    let hFS : Antitone FS :=
      fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
    let GT := (gradedNovikovBulkGrading R H' GH' M degM d).piece
    let FT : ℕ → Submodule R _ :=
      fun n => (gradedNovikovBulkFiltration R H' M wt d n).map eP'.toLinearMap
    let hFT : Antitone FT :=
      fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H' M wt d hmn)
    -- Cutoff already used by `gradedNovikovBulkCoeff`: above the weight of `q` and every
    -- index or exponent in `mb`, so the coefficient factors through this filtration stage.
    let N : ℕ := max (Nat.floor (max 0 (wt q)))
      (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
      (NativeFilteredGradedModuleCompletion.proj GS FS hFS w N y)
    have hmk : NativeFilteredGradedModuleCompletion.proj GT FT hFT (w + 0) N (Φ y) =
        Submodule.Quotient.mk (g.restrict (hG w) u) := by
      rw [NativeFilteredGradedModuleCompletion.proj_map GS FS hFS GT FT hFT g 0 hG hFF w y hy N,
        ← hu]
      rfl
    have hmove : eP'.symm (g u.1) = g0 (eP.symm u.1) := by
      have hg : g u.1 = eP' (g0 (eP.symm u.1)) := by
        have hc := hcomm (eP.symm u.1)
        rwa [LinearEquiv.apply_symm_apply eP u.1] at hc
      rw [hg]
      exact LinearEquiv.symm_apply_apply eP' (g0 (eP.symm u.1))
    have htrans :
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H') (M := M) d q mb
            (eP'.symm (g u.1)) =
          f (BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
            (eP.symm u.1)) := by
      rw [hmove]
      exact BlowupCoefficientRings.coneTensorCoefficient_map d q mb f (eP.symm u.1)
    have hcoeff_src : gradedNovikovBulkCoeff R H GH M degM wt d q mb y =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm u.1) := by
      have hy_eq := hhom GS FS hFS w y hy
      unfold gradedNovikovBulkCoeff
      erw [← NativeFilteredGradedModuleCompletion.toModule_equiv GS FS hFS _ y]
      erw [hy_eq]
      erw [DirectSum.toModule_lof]
      extract_lets
      erw [LinearMap.comp_apply]
      erw [← NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS w N y]
      erw [← hu]
      erw [Submodule.liftQ_apply]
    have hcoeff_tgt : gradedNovikovBulkCoeff R H' GH' M degM wt d q mb (Φ y) =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H') (M := M) d q mb
          (eP'.symm (g u.1)) := by
      have hΦ_eq := hhom GT FT hFT (w + 0) (Φ y) hy'
      unfold gradedNovikovBulkCoeff
      erw [← NativeFilteredGradedModuleCompletion.toModule_equiv GT FT hFT _ (Φ y)]
      erw [hΦ_eq]
      erw [DirectSum.toModule_lof]
      extract_lets
      erw [LinearMap.comp_apply]
      erw [← NativeFilteredGradedModuleCompletion.proj_eq_limit_π GT FT hFT (w + 0) N (Φ y)]
      erw [hmk]
      erw [Submodule.liftQ_apply]
    rw [hcoeff_tgt, hcoeff_src]
    exact htrans
  · erw [LinearMap.map_zero Φ, LinearMap.map_zero, LinearMap.map_zero]
  · intro y z hy hz
    erw [LinearMap.map_add Φ, LinearMap.map_add, LinearMap.map_add, hy, hz, LinearMap.map_add]

/-- Every coefficient value `u ∈ H` occurs as the coefficient of an element of
the graded Novikov and bulk completion supported at a single Novikov degree
`q0` and bulk monomial `mb0`: the finite tensor `u ⊗ q0 ⊗ mb0` includes into
the completion. -/
theorem gradedNovikovBulkCompletion_exists_single (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) (q0 : M) (mb0 : BulkIndex[d]) (u : H) :
    ∃ x : gradedNovikovBulkCompletion R H GH M degM wt d,
      (∀ q mb, (q ≠ q0 ∨ mb ≠ mb0) →
        gradedNovikovBulkCoeff R H GH M degM wt d q mb x = 0) ∧
      gradedNovikovBulkCoeff R H GH M degM wt d q0 mb0 x = u := by
  classical
  let eB : BulkPoly[R, d] ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) :=
    (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) eB
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB0 : TauCeti.InternalGrading R BulkPoly[R, d] ℤ := natConeBulkSuperGrading R d
  let GB : TauCeti.InternalGrading R
      (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) ℤ := coneBulkSuperGrading R d
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  have hGpiece : GS = ((GH.tensorProduct GM).tensorProduct GB).piece := by
    show (gradedNovikovBulkGrading R H GH M degM d).piece =
      ((GH.tensorProduct GM).tensorProduct GB).piece
    unfold gradedNovikovBulkGrading
    rfl
  let bulkW : ℤ := (CountableSuperPolynomialAlgebra.monomialBidegree d mb0).1
  have hBmem : B mb0 ∈ GB0.piece bulkW := by
    change B mb0 ∈ (natConeBulkSuperGrading R d).piece bulkW
    rw [natConeBulkSuperGrading_piece R d bulkW]
    have hcomponent : B mb0 ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d
        (bulkW, (CountableSuperPolynomialAlgebra.monomialBidegree d mb0).2) := by
      exact Submodule.subset_span ⟨mb0, rfl, rfl⟩
    exact (le_iSup (fun par : ZMod 2 =>
      CountableSuperPolynomialAlgebra.homogeneousComponent R d (bulkW, par))
      (CountableSuperPolynomialAlgebra.monomialBidegree d mb0).2) hcomponent
  have hBmemSuper : eB (B mb0) ∈ GB.piece bulkW := by
    have heB : eB = (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv := rfl
    rw [heB, show GB.piece bulkW = _ from coneBulkSuperGrading_piece R d bulkW]
    exact ⟨B mb0, hBmem, rfl⟩
  have hmem : ∀ w : ℤ, eP (((DirectSum.decompose GH.piece u w : H) ⊗ₜ[R]
        AddMonoidAlgebra.single q0 (1 : R)) ⊗ₜ[R] B mb0) ∈ GS ((w + degM q0) + bulkW) := by
    intro w
    have hinner : (DirectSum.decompose GH.piece u w : H) ⊗ₜ[R]
          AddMonoidAlgebra.single q0 (1 : R) ∈
        (GH.tensorProduct GM).piece (w + degM q0) :=
      TauCeti.InternalGrading.tmul_mem_tensorProduct GH GM
        (DirectSum.decompose GH.piece u w).2
        (AddMonoidAlgebra.single_mem_gradeBy degM q0 (1 : R))
    have htmul : (((DirectSum.decompose GH.piece u w : H) ⊗ₜ[R]
          AddMonoidAlgebra.single q0 (1 : R)) ⊗ₜ[R] eB (B mb0)) ∈
        ((GH.tensorProduct GM).tensorProduct GB).piece ((w + degM q0) + bulkW) :=
      TauCeti.InternalGrading.tmul_mem_tensorProduct _ _ hinner hBmemSuper
    have hePtmul : eP (((DirectSum.decompose GH.piece u w : H) ⊗ₜ[R]
          AddMonoidAlgebra.single q0 (1 : R)) ⊗ₜ[R] B mb0) =
        (((DirectSum.decompose GH.piece u w : H) ⊗ₜ[R]
          AddMonoidAlgebra.single q0 (1 : R)) ⊗ₜ[R] eB (B mb0)) := by
      simp [eP]
    rw [hGpiece, hePtmul]
    exact htmul
  have hhom : ∀ {K₀ : Type} [AddCommGroup K₀] [Module R K₀] (G₀ : ℤ → Submodule R K₀)
      (F₀ : ℕ → Submodule R K₀) (hF₀ : Antitone F₀) (w : ℤ)
      (y : NativeFilteredGradedModuleCompletion.completion G₀ F₀ hF₀),
      y ∈ NativeFilteredGradedModuleCompletion.piece G₀ F₀ hF₀ w →
      NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y =
        DirectSum.lof R ℤ _ w (NativeFilteredGradedModuleCompletion.equiv G₀ F₀ hF₀ y w) := by
    intro K₀ _ _ G₀ F₀ hF₀ w y hy
    apply DFinsupp.ext
    intro v
    by_cases hv : v = w
    · subst hv
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w v _ hv]
      apply Limits.Concrete.limit_ext
      intro n
      have h0 := (NativeFilteredGradedModuleCompletion.mem_piece_iff G₀ F₀ hF₀ w y).1 hy v n.unop hv
      rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π] at h0
      rw [map_zero]
      exact h0
  have hcoeff_of : ∀ (W : ℤ)
      (pSuper : (H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) (hp : pSuper ∈ GS W)
      (q : M) (mb : BulkIndex[d]),
      gradedNovikovBulkCoeff R H GH M degM wt d q mb
          (NativeFilteredGradedModuleCompletion.of GS FS hFS W ⟨pSuper, hp⟩) =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
          (eP.symm pSuper) := by
    intro W pSuper hp q mb
    let N : ℕ := max (Nat.floor (max 0 (wt q)))
      (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
    have hy : NativeFilteredGradedModuleCompletion.of GS FS hFS W ⟨pSuper, hp⟩ ∈
        NativeFilteredGradedModuleCompletion.piece GS FS hFS W :=
      NativeFilteredGradedModuleCompletion.of_mem_piece GS FS hFS W ⟨pSuper, hp⟩
    have hu : Submodule.Quotient.mk ⟨pSuper, hp⟩ =
        NativeFilteredGradedModuleCompletion.proj GS FS hFS W N
          (NativeFilteredGradedModuleCompletion.of GS FS hFS W ⟨pSuper, hp⟩) :=
      (NativeFilteredGradedModuleCompletion.proj_of GS FS hFS W N ⟨pSuper, hp⟩).symm
    have hy_eq := hhom GS FS hFS W _ hy
    unfold gradedNovikovBulkCoeff
    erw [← NativeFilteredGradedModuleCompletion.toModule_equiv GS FS hFS _
      (NativeFilteredGradedModuleCompletion.of GS FS hFS W ⟨pSuper, hp⟩)]
    erw [hy_eq]
    erw [DirectSum.toModule_lof]
    extract_lets
    erw [LinearMap.comp_apply]
    erw [← NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS W N
      (NativeFilteredGradedModuleCompletion.of GS FS hFS W ⟨pSuper, hp⟩)]
    erw [← hu]
    erw [Submodule.liftQ_apply]
  have hterm : ∀ (w : ℤ) (q : M) (mb : BulkIndex[d]),
      gradedNovikovBulkCoeff R H GH M degM wt d q mb
          (NativeFilteredGradedModuleCompletion.of GS FS hFS ((w + degM q0) + bulkW)
            ⟨eP (((DirectSum.decompose GH.piece u w : H) ⊗ₜ[R]
                AddMonoidAlgebra.single q0 (1 : R)) ⊗ₜ[R] B mb0), hmem w⟩) =
        if q = q0 ∧ mb = mb0 then (DirectSum.decompose GH.piece u w : H) else 0 := by
    intro w q mb
    rw [hcoeff_of ((w + degM q0) + bulkW) _ _ q mb, LinearEquiv.symm_apply_apply,
      BlowupCoefficientRings.coneTensorCoefficient_tmul]
    by_cases hq : q = q0 <;> by_cases hmb : mb = mb0
    · subst hq
      subst hmb
      simp [B]
    · simp [hq, hmb, B]
    · simp [hq, hmb, B]
    · simp [hq, hmb, B]
  refine ⟨∑ w ∈ (DirectSum.decompose GH.piece u).support,
    NativeFilteredGradedModuleCompletion.of GS FS hFS ((w + degM q0) + bulkW)
      ⟨eP (((DirectSum.decompose GH.piece u w : H) ⊗ₜ[R]
          AddMonoidAlgebra.single q0 (1 : R)) ⊗ₜ[R] B mb0), hmem w⟩, ?_, ?_⟩
  · intro q mb hne
    refine Eq.trans (map_sum _ _ _) ?_
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [hterm w q mb, if_neg]
    rintro ⟨rfl, rfl⟩
    cases hne with
    | inl h => exact h rfl
    | inr h => exact h rfl
  · refine Eq.trans (map_sum _ _ _) ?_
    rw [Finset.sum_congr rfl (s₂ := (DirectSum.decompose GH.piece u).support)
      (fun w _ => by rw [hterm w q0 mb0, if_pos ⟨rfl, rfl⟩])]
    exact DirectSum.sum_support_decompose GH.piece u

end HodgeAtoms
