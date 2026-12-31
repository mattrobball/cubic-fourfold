module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import HodgeAtoms.Nodes.def.iritani.master_borel_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import Mathlib.CategoryTheory.Groupoid.Discrete

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The homogeneous localization degree submodules `localizedBorelLoopDegree Y R` form an internal
`ℤ`-grading of `LocalizedBorelLoopCohomology Y R`. -/
theorem localizedBorelLoopDegree_isInternal (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] :
    DirectSum.IsInternal (localizedBorelLoopDegree Y R) := by
  classical
  let D : Submonoid (MvPolynomial Bool R) :=
    Submonoid.closure {f : MvPolynomial Bool R | f ≠ 0 ∧ ∃ m : ℕ, f.IsHomogeneous m}
  let B := BorelLoopCohomologyRing Y R
  let L := LocalizedBorelLoopCohomology Y R
  have hD_hom : ∀ s : D, ∃ m : ℕ, s.val.IsHomogeneous m := by
    intro ⟨s, hs⟩
    induction hs using Submonoid.closure_induction with
    | mem x hx => exact hx.2
    | one => exact ⟨0, MvPolynomial.isHomogeneous_one Bool R⟩
    | mul x y _ _ hx hy =>
      obtain ⟨mx, hmx⟩ := hx
      obtain ⟨my, hmy⟩ := hy
      exact ⟨mx + my, hmx.mul hmy⟩
  have hC_mem : ∀ c : R, algebraMap (MvPolynomial Bool R) B (MvPolynomial.C c) ∈ borelLoopGrading Y 0 := by
    intro c n k h
    have hval : algebraMap (MvPolynomial Bool R) B (MvPolynomial.C c) =
        Polynomial.C (algebraMap R (BorelCohomologyRing Y R) c) := by
      change (borelLoopParamCenterHom Y ⟨borelLambda Y R,
        Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ (MvPolynomial.C c)).1 = _
      rw [borelLoopParamCenterHom_C]
    rw [hval, Polynomial.coeff_C]
    split_ifs with hn
    · subst hn
      rw [Algebra.algebraMap_eq_smul_one, DirectSum.smul_apply]
      have hk : k ≠ 0 := by omega
      change c • ((1 : BorelCohomologyRing Y R) k) = 0
      rw [DirectSum.one_def, DirectSum.of_eq_of_ne 0 k _ hk, smul_zero]
    · simp
  have hX_true_mem : algebraMap (MvPolynomial Bool R) B (MvPolynomial.X true) ∈ borelLoopGrading Y 2 := by
    intro n k h
    have hval : algebraMap (MvPolynomial Bool R) B (MvPolynomial.X true) = Polynomial.C (borelLambda Y R) := by
      change (borelLoopParamCenterHom Y ⟨borelLambda Y R,
        Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ (MvPolynomial.X true)).1 = _
      rw [borelLoopParamCenterHom_X_true]
    rw [hval, Polynomial.coeff_C]
    split_ifs with hn
    · subst hn
      have hk : k ≠ 2 := by omega
      unfold borelLambda
      exact DirectSum.of_eq_of_ne 2 k _ hk
    · simp
  have hX_false_mem : algebraMap (MvPolynomial Bool R) B (MvPolynomial.X false) ∈ borelLoopGrading Y 2 := by
    intro n k h
    have hval : algebraMap (MvPolynomial Bool R) B (MvPolynomial.X false) = Polynomial.X := by
      change (borelLoopParamCenterHom Y ⟨borelLambda Y R,
        Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ (MvPolynomial.X false)).1 = _
      rw [borelLoopParamCenterHom_X_false]
    rw [hval, Polynomial.coeff_X]
    split_ifs with hn
    · subst hn
      have hk : k ≠ 0 := by omega
      change (1 : BorelCohomologyRing Y R) k = 0
      rw [DirectSum.one_def, DirectSum.of_eq_of_ne 0 k _ hk]
    · simp
  have hAlg_hom : ∀ (p : MvPolynomial Bool R) (m : ℕ), p.IsHomogeneous m →
      algebraMap (MvPolynomial Bool R) B p ∈ borelLoopGrading Y (2 * m) := by
    intro p m hp
    rw [p.as_sum, map_sum]
    refine AddSubgroup.sum_mem _ fun d hd => ?_
    have hdeg : d true + d false = m := by
      have hsum := hp (MvPolynomial.mem_support_iff.mp hd)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hsum
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at hsum
      exact hsum
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.C (p.coeff d) * MvPolynomial.X true ^ d true * MvPolynomial.X false ^ d false := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_bool, mul_assoc]
    rw [hmon, map_mul, map_mul, map_pow, map_pow]
    have h1 := hC_mem (p.coeff d)
    have h2 : algebraMap (MvPolynomial Bool R) B (MvPolynomial.X true) ^ d true ∈
        borelLoopGrading Y (d true • 2) :=
      SetLike.pow_mem_graded (d true) hX_true_mem
    have h3 : algebraMap (MvPolynomial Bool R) B (MvPolynomial.X false) ^ d false ∈
        borelLoopGrading Y (d false • 2) :=
      SetLike.pow_mem_graded (d false) hX_false_mem
    have h123 := SetLike.mul_mem_graded (SetLike.mul_mem_graded h1 h2) h3
    convert h123 using 2
    simp only [smul_eq_mul]
    omega
  have hsmul_hom : ∀ (t : MvPolynomial Bool R) (m : ℕ) (p : B) (n : ℕ),
      t.IsHomogeneous m → p ∈ borelLoopGrading Y n →
      t • p ∈ borelLoopGrading Y (2 * m + n) := by
    intro t m p n ht hp
    rw [Algebra.smul_def]
    exact SetLike.mul_mem_graded (hAlg_hom t m ht) hp
  have hsmul_R_eq : ∀ (r : R) (p : B), r • p = (MvPolynomial.C r : MvPolynomial Bool R) • p := by
    intro r p
    rw [Algebra.smul_def, Algebra.smul_def]
    congr 1
    change Polynomial.C (algebraMap R (BorelCohomologyRing Y R) r) = _
    symm
    change (borelLoopParamCenterHom Y ⟨borelLambda Y R,
      Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ (MvPolynomial.C r)).1 = _
    rw [borelLoopParamCenterHom_C]
  have hsmul_R : ∀ (r : R) (p : B) (n : ℕ), p ∈ borelLoopGrading Y n → r • p ∈ borelLoopGrading Y n := by
    intro r p n hp
    rw [hsmul_R_eq]
    simpa only [Nat.mul_zero, zero_add] using hsmul_hom (MvPolynomial.C r) 0 p n (MvPolynomial.isHomogeneous_C Bool r) hp
  have hmk_mul : ∀ (s t : D) (p : B),
      Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p =
      Localization.mk 1 (s * t) ⊗ₜ[MvPolynomial Bool R] (t.val • p) := by
    intro s t p
    have hfrac : Localization.mk 1 s = t.val • Localization.mk 1 (s * t) := by
      rw [Algebra.smul_def, Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply,
        IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_eq_iff_eq]
      simp
    rw [hfrac, TensorProduct.smul_tmul]
  have hzero_iff : ∀ (s : D) (p : B),
      (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p : L) = 0 ↔ ∃ t : D, t.val • p = 0 := by
    intro s p
    have : IsLocalizedModule D (TensorProduct.mk (MvPolynomial Bool R) (HomogeneousParameterLocalization R) B 1) :=
      IsLocalization.tensorProduct_isLocalizedModule D (HomogeneousParameterLocalization R)
    constructor
    · intro h0
      have h1 : (1 : HomogeneousParameterLocalization R) ⊗ₜ[MvPolynomial Bool R] p = (0 : L) := by
        have hs : s.val • (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p : L) =
            (1 : HomogeneousParameterLocalization R) ⊗ₜ[MvPolynomial Bool R] p := by
          rw [TensorProduct.smul_tmul', Algebra.smul_def, Localization.mk_eq_mk'_apply,
            IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self]
        rw [← hs, h0, smul_zero]
      have h2 := (IsLocalizedModule.eq_zero_iff D
        (TensorProduct.mk (MvPolynomial Bool R) (HomogeneousParameterLocalization R) B 1)).mp h1
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      rw [hmk_mul s t p, ht, TensorProduct.tmul_zero]
  by_cases hsub : Subsingleton R
  · have : Subsingleton L := by
      let : Subsingleton (HomogeneousParameterLocalization R) := inferInstance
      infer_instance
    constructor
    · intro v w _; exact Subsingleton.elim v w
    · intro x; exact ⟨0, Subsingleton.elim _ _⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hs0_mem : (MvPolynomial.X false : MvPolynomial Bool R) ∈ D :=
      Submonoid.subset_closure ⟨MvPolynomial.X_ne_zero false, 1, MvPolynomial.isHomogeneous_X R false⟩
    let s0 : D := ⟨MvPolynomial.X false, hs0_mem⟩
    have hs0_hom : ∀ m : ℕ, (s0 ^ m).val.IsHomogeneous m := by
      intro m
      induction m with
      | zero => simpa using MvPolynomial.isHomogeneous_one Bool R
      | succ m ih =>
        simpa [pow_succ] using ih.mul (MvPolynomial.isHomogeneous_X R false)
    have hmem_rep : ∀ (d : ℤ) (x : L), x ∈ localizedBorelLoopDegree Y R d →
        ∃ (p : B) (n : ℕ) (s : D) (m : ℕ),
          p ∈ borelLoopGrading Y n ∧ s.val.IsHomogeneous m ∧ (n : ℤ) - 2 * (m : ℤ) = d ∧
          x = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p := by
      intro d x hx
      refine Submodule.span_induction
        (p := fun x _ => ∃ (p : B) (n : ℕ) (s : D) (m : ℕ),
          p ∈ borelLoopGrading Y n ∧ s.val.IsHomogeneous m ∧ (n : ℤ) - 2 * (m : ℤ) = d ∧
          x = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨p, n, s, m, hp, hs, hd, rfl⟩
        exact ⟨p, n, s, m, hp, hs, hd, rfl⟩
      · let m := Int.toNat (-d)
        let n := Int.toNat (d + 2 * (m : ℤ))
        refine ⟨0, n, s0 ^ m, m, (borelLoopGrading Y n).zero_mem, hs0_hom m, ?_, by simp⟩
        omega
      · rintro _ _ _ _ ⟨p₁, n₁, s₁, m₁, hp₁, hs₁, hd₁, rfl⟩ ⟨p₂, n₂, s₂, m₂, hp₂, hs₂, hd₂, rfl⟩
        have hdeg_eq : 2 * m₂ + n₁ = 2 * m₁ + n₂ := by omega
        refine ⟨s₂.val • p₁ + s₁.val • p₂, 2 * m₂ + n₁, s₁ * s₂, m₁ + m₂, ?_, hs₁.mul hs₂, by omega, ?_⟩
        · refine (borelLoopGrading Y (2 * m₂ + n₁)).add_mem (hsmul_hom s₂.val m₂ p₁ n₁ hs₂ hp₁) ?_
          rw [hdeg_eq]
          exact hsmul_hom s₁.val m₁ p₂ n₂ hs₁ hp₂
        · rw [TensorProduct.tmul_add, ← hmk_mul s₁ s₂ p₁, mul_comm s₁ s₂, ← hmk_mul s₂ s₁ p₂]
      · rintro r _ _ ⟨p, n, s, m, hp, hs, hd, rfl⟩
        refine ⟨r • p, n, s, m, hsmul_R r p n hp, hs, hd, ?_⟩
        rw [hsmul_R_eq r p, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']
        change (r : R) • (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p : L) =
          (MvPolynomial.C r • Localization.mk 1 s) ⊗ₜ[MvPolynomial Bool R] p
        rw [TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
    constructor
    · -- Injectivity of DirectSum.coeLinearMap
      suffices hker : ∀ v : ⨁ d : ℤ, localizedBorelLoopDegree Y R d,
          DirectSum.coeLinearMap (localizedBorelLoopDegree Y R) v = 0 → v = 0 by
        intro v w hvw
        change DirectSum.coeLinearMap (localizedBorelLoopDegree Y R) v =
          DirectSum.coeLinearMap (localizedBorelLoopDegree Y R) w at hvw
        have h0 : v + (-1 : R) • w = 0 := hker (v + (-1 : R) • w) (by
          rw [map_add, map_smul, hvw]
          conv_lhs => arg 1; rw [← one_smul R (DirectSum.coeLinearMap (localizedBorelLoopDegree Y R) w)]
          rw [← add_smul, add_neg_cancel, zero_smul])
        ext d
        have hd0 : ((v d : localizedBorelLoopDegree Y R d) : L) +
            -((w d : localizedBorelLoopDegree Y R d) : L) = 0 := by
          have := congrArg (fun u : ⨁ d : ℤ, localizedBorelLoopDegree Y R d =>
            ((u d : localizedBorelLoopDegree Y R d) : L)) h0
          simpa [DirectSum.add_apply, DirectSum.smul_apply] using this
        exact add_neg_eq_zero.mp hd0
      intro v hv
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at hv
      have hchoose : ∀ d : ℤ, ∃ (p : B) (n : ℕ) (s : D) (m : ℕ),
          p ∈ borelLoopGrading Y n ∧ s.val.IsHomogeneous m ∧ (n : ℤ) - 2 * (m : ℤ) = d ∧
          ((v d : localizedBorelLoopDegree Y R d) : L) = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p :=
        fun d => hmem_rep d (v d).1 (v d).2
      choose p n s m hp hs hd hrep using hchoose
      let s_all : D := ∏ d ∈ v.support, s d
      let M_all : ℕ := ∑ d ∈ v.support, m d
      have hs_all_hom : ∀ (S : Finset ℤ), (∏ d ∈ S, s d).val.IsHomogeneous (∑ d ∈ S, m d) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one Bool R
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact (hs a).mul ih
      let s_rest (d : ℤ) : D := ∏ d' ∈ v.support.erase d, s d'
      let q (d : ℤ) : B := (s_rest d).val • p d
      have hq_rep : ∀ d ∈ v.support,
          ((v d : localizedBorelLoopDegree Y R d) : L) =
            Localization.mk 1 s_all ⊗ₜ[MvPolynomial Bool R] q d := by
        intro d hd_mem
        have hmul : s d * s_rest d = s_all := Finset.mul_prod_erase v.support s hd_mem
        rw [hrep d, hmk_mul (s d) (s_rest d) (p d), hmul]
      have hsum_zero : (Localization.mk 1 s_all ⊗ₜ[MvPolynomial Bool R] (∑ d ∈ v.support, q d) : L) = 0 := by
        rw [TensorProduct.tmul_sum]
        calc ∑ d ∈ v.support, (Localization.mk 1 s_all ⊗ₜ[MvPolynomial Bool R] q d : L)
            = ∑ d ∈ v.support, ((v d : localizedBorelLoopDegree Y R d) : L) :=
              Finset.sum_congr rfl fun d hd_mem => (hq_rep d hd_mem).symm
          _ = 0 := hv
      obtain ⟨t, ht⟩ := (hzero_iff s_all (∑ d ∈ v.support, q d)).mp hsum_zero
      obtain ⟨kt, hkt⟩ := hD_hom t
      rw [Finset.smul_sum] at ht
      have htq_mem : ∀ d ∈ v.support,
          t.val • q d ∈ borelLoopGrading Y (2 * kt + (2 * (∑ d' ∈ v.support.erase d, m d') + n d)) := by
        intro d hd_mem
        exact hsmul_hom t.val kt (q d) _ hkt
          (hsmul_hom (s_rest d).val (∑ d' ∈ v.support.erase d, m d') (p d) (n d)
            (hs_all_hom (v.support.erase d)) (hp d))
      have hdeg_inj : ∀ d ∈ v.support,
          ((2 * kt + (2 * (∑ d' ∈ v.support.erase d, m d') + n d) : ℕ) : ℤ) =
            d + 2 * (M_all : ℤ) + 2 * (kt : ℤ) := by
        intro d hd_mem
        have hsum_m : m d + ∑ d' ∈ v.support.erase d, m d' = M_all :=
          Finset.add_sum_erase v.support m hd_mem
        have hdd := hd d
        omega
      ext d
      by_cases hd_mem : d ∈ v.support
      · change ((v d : localizedBorelLoopDegree Y R d) : L) = 0
        rw [hq_rep d hd_mem, hzero_iff]
        refine ⟨t, ?_⟩
        let N_d := 2 * kt + (2 * (∑ d' ∈ v.support.erase d, m d') + n d)
        let decomp := DirectSum.decomposeAddEquiv (borelLoopGrading (R := R) Y)
        have hdecomp : decomp (∑ d' ∈ v.support, t.val • q d') N_d = 0 := by
          rw [ht, map_zero, DirectSum.zero_apply]
        rw [map_sum, DirectSum.sum_apply] at hdecomp
        have hsingle : ∀ d' ∈ v.support, d' ≠ d →
            (decomp (t.val • q d') N_d : B) = 0 := by
          intro d' hd'_mem hne
          let N_d' := 2 * kt + (2 * (∑ e ∈ v.support.erase d', m e) + n d')
          have hNne : N_d' ≠ N_d := by
            intro heq
            have h1 := hdeg_inj d' hd'_mem
            have h2 := hdeg_inj d hd_mem
            omega
          change (DirectSum.decompose (borelLoopGrading (R := R) Y) (t.val • q d') N_d : B) = 0
          rw [DirectSum.decompose_of_mem (borelLoopGrading (R := R) Y) (htq_mem d' hd'_mem)]
          rw [DirectSum.of_eq_of_ne N_d' N_d _ hNne.symm]
          rfl
        have hval := congrArg (borelLoopGrading (R := R) Y N_d).subtype hdecomp
        rw [map_sum, map_zero, Finset.sum_eq_single d] at hval
        · change (DirectSum.decompose (borelLoopGrading (R := R) Y) (t.val • q d) N_d : B) = 0 at hval
          rw [DirectSum.decompose_of_mem (borelLoopGrading (R := R) Y) (htq_mem d hd_mem),
            DirectSum.of_eq_same] at hval
          exact hval
        · intro d' hd'_mem hne; exact hsingle d' hd'_mem hne
        · intro hnot; exact absurd hd_mem hnot
      · exact congrArg Subtype.val (DFinsupp.notMem_support_iff.mp hd_mem)
    · -- Surjectivity of DirectSum.coeLinearMap
      intro x
      change x ∈ LinearMap.range (DirectSum.coeLinearMap (localizedBorelLoopDegree Y R))
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => exact Submodule.add_mem _ hx hy
      | tmul a p =>
        induction a using Localization.induction_on with
        | H c =>
          rcases c with ⟨r, s⟩
          have hrew : (Localization.mk r s ⊗ₜ[MvPolynomial Bool R] p : L) =
              Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] (r • p) := by
            have hfrac : Localization.mk r s = r • Localization.mk 1 s := by
              rw [Algebra.smul_def, Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply,
                IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
            rw [hfrac, TensorProduct.smul_tmul]
          rw [hrew]
          obtain ⟨ms, hms⟩ := hD_hom s
          have hrp : r • p = ∑ k ∈ (DirectSum.decompose (borelLoopGrading (R := R) Y) (r • p)).support,
              ((DirectSum.decompose (borelLoopGrading (R := R) Y) (r • p) k : borelLoopGrading Y k) : B) := by
            conv_lhs => rw [← (DirectSum.decompose (borelLoopGrading (R := R) Y)).symm_apply_apply (r • p)]
            change DirectSum.coeAddMonoidHom (borelLoopGrading (R := R) Y) _ = _
            rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
          rw [hrp, TensorProduct.tmul_sum]
          refine Submodule.sum_mem _ fun k _ => ?_
          have hmem : (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R]
              ((DirectSum.decompose (borelLoopGrading (R := R) Y) (r • p) k : borelLoopGrading Y k) : B) : L) ∈
              localizedBorelLoopDegree Y R ((k : ℤ) - 2 * (ms : ℤ)) :=
            Submodule.subset_span ⟨_, k, s, ms, (DirectSum.decompose (borelLoopGrading (R := R) Y) (r • p) k).2,
              hms, rfl, rfl⟩
          exact ⟨DirectSum.of (fun d => localizedBorelLoopDegree Y R d) ((k : ℤ) - 2 * (ms : ℤ)) ⟨_, hmem⟩,
            DirectSum.coeLinearMap_of _ _ _⟩


end HodgeAtoms
