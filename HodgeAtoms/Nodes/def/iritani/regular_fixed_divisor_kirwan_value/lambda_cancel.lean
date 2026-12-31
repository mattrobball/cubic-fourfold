module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.borel_lambda_injective
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivial_borel_loop_base_change
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- On a space with trivial torus action, the only expansion at infinity of the zero loop class
is zero. -/
@[blueprint "borel_loop_expansion_at_infinity_zero_coeff"]
theorem borelLoopExpansionAtInfinity_zero_coeff (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (a : ℤ → BorelCohomologyRing F ℂ) (h : BorelLoopExpansionAtInfinity F ℂ 0 a) (i : ℤ) :
    a i = 0 := by
  obtain ⟨⟨N, hN⟩, s, p, hinj, hv, hconv⟩ :=
    (borelLoopExpansionAtInfinity_iff F ℂ 0 a).mp h
  have hv0 : Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p = 0 := hv.symm
  have hmul := congrArg
    (fun x : LocalizedBorelLoopCohomology F ℂ =>
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) s.val * x) hv0
  rw [mul_zero, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hmul
  have hs1 : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s.val *
      Localization.mk 1 s = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
      Localization.mk_self]
  rw [hs1] at hmul
  have hp : p = 0 := by
    apply borelLoopToRational_injective F htriv
    rw [borelLoopToRational_apply, map_zero]
    exact hmul
  apply hinj a ⟨N, hN⟩
  intro i
  rw [hconv i, hp]
  simp

/-- On a space with trivial torus action, a factor `λ` can be cancelled from an expansion at
infinity. -/
@[blueprint "borel_loop_expansion_at_infinity_of_lambda_mul"]
theorem borelLoopExpansionAtInfinity_of_lambda_mul (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (psi : LocalizedBorelLoopCohomology F ℂ) (beta : ℤ → BorelCohomologyRing F ℂ)
    (h : BorelLoopExpansionAtInfinity F ℂ (localizedLambda F * psi)
      (fun i => borelLambda F ℂ * beta i)) :
    BorelLoopExpansionAtInfinity F ℂ psi beta := by
  classical
  obtain ⟨⟨N, hN⟩, s, q, hinj, hv, hconv⟩ :=
    (borelLoopExpansionAtInfinity_iff F ℂ (localizedLambda F * psi)
      (fun i => borelLambda F ℂ * beta i)).mp h
  have hlambda_inj : Function.Injective (fun x : BorelCohomologyRing F ℂ =>
      borelLambda F ℂ * x) := by
    intro x y hxy
    apply borelLambdaNeg_mul_injective F htriv
    dsimp only at hxy ⊢
    rw [neg_mul, neg_mul, hxy]
  have hbeta : ∃ N : ℤ, ∀ i > N, beta i = 0 := by
    refine ⟨N, fun i hi => ?_⟩
    apply hlambda_inj
    simpa using hN i hi
  let conv (b : ℤ → BorelCohomologyRing F ℂ) (i : ℤ) :=
    ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s.val).sum
      (fun j c => c * b (i - j))
  have hconv' (i : ℤ) :
      conv (fun k => borelLambda F ℂ * beta k) i =
        if 0 ≤ i then q.coeff i.toNat else 0 := by
    exact hconv i
  have hsum (i : ℤ) :
      conv (fun k => borelLambda F ℂ * beta k) i =
        borelLambda F ℂ * conv beta i := by
    dsimp [conv]
    unfold Polynomial.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    exact (mul_assoc _ _ _).symm.trans
      ((congrArg (· * beta (i - j)) (borelLambda_comm F ℂ _).symm).trans (mul_assoc _ _ _))
  have hconv_beta (i : ℤ) :
      borelLambda F ℂ * conv beta i =
        if 0 ≤ i then q.coeff i.toNat else 0 := by
    rw [← hsum i]
    exact hconv' i
  have hconv_beta_neg {i : ℤ} (hi : i < 0) : conv beta i = 0 := by
    apply hlambda_inj
    have hh := hconv_beta i
    rw [if_neg (not_le.mpr hi)] at hh
    simpa using hh
  have hconv_beta_high {i : ℤ} (hi : (q.natDegree : ℤ) < i) : conv beta i = 0 := by
    have hi0 : 0 ≤ i := by omega
    have hcoeff : q.coeff i.toNat = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hinat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi0
      omega
    apply hlambda_inj
    have hh := hconv_beta i
    rw [if_pos hi0, hcoeff] at hh
    simpa using hh
  let q' : BorelLoopCohomologyRing F ℂ :=
    ∑ n ∈ Finset.range (q.natDegree + 1),
      Polynomial.monomial n (conv beta (n : ℤ))
  have hq'_coeff_low (n : ℕ) (hn : n ≤ q.natDegree) :
      q'.coeff n = conv beta (n : ℤ) := by
    have hnmem : n ∈ Finset.range (q.natDegree + 1) := by
      simp only [Finset.mem_range]
      omega
    dsimp [q']
    rw [Polynomial.finsetSum_coeff]
    calc
      _ = (Polynomial.monomial n (conv beta (n : ℤ))).coeff n := by
        apply Finset.sum_eq_single_of_mem n hnmem
        intro b hb hbn
        rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne' hbn
      _ = _ := by
        rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_same
  have hq'_coeff_high (n : ℕ) (hn : q.natDegree < n) : q'.coeff n = 0 := by
    have hnnot : n ∉ Finset.range (q.natDegree + 1) := by
      simp only [Finset.mem_range, not_lt]
      omega
    dsimp [q']
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Polynomial.coeff_monomial]
    apply Finsupp.single_eq_of_ne
    intro hnb
    subst b
    exact hnnot hb
  have hq_eq : Polynomial.C (borelLambda F ℂ) * q' = q := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_C_mul]
    by_cases hn : n ≤ q.natDegree
    · rw [hq'_coeff_low n hn]
      simpa using hconv_beta (n : ℤ)
    · have hn' : q.natDegree < n := by omega
      rw [hq'_coeff_high n hn', mul_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt hn']
  have hX : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
      (MvPolynomial.X true) = Polynomial.C (borelLambda F ℂ) :=
    borelLoopParamCenterHom_X_true F _
  have hmul_tensor :
      localizedLambda F * (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] q') =
        Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ]
          (Polynomial.C (borelLambda F ℂ) * q') := by
    rw [localizedLambda_def, ← Algebra.smul_def, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul, Algebra.smul_def, hX]
  have hpsi : psi = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] q' := by
    apply (isUnit_localizedLambda F).mul_left_cancel
    rw [hv, hmul_tensor, hq_eq]
  have hconv_beta_of_nonneg (i : ℤ) (hi : 0 ≤ i) :
      conv beta i = q'.coeff i.toNat := by
    by_cases hn : i.toNat ≤ q.natDegree
    · rw [hq'_coeff_low i.toNat hn, Int.toNat_of_nonneg hi]
    · have hn' : q.natDegree < i.toNat := by omega
      rw [hq'_coeff_high i.toNat hn']
      apply hconv_beta_high
      have hinat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
      omega
  refine (borelLoopExpansionAtInfinity_iff F ℂ psi beta).mpr
    ⟨hbeta, s, q', hinj, hpsi, ?_⟩
  intro i
  change conv beta i = if 0 ≤ i then q'.coeff i.toNat else 0
  by_cases hi : 0 ≤ i
  · rw [if_pos hi, hconv_beta_of_nonneg i hi]
  · rw [if_neg hi, hconv_beta_neg (by omega)]

end HodgeAtoms
