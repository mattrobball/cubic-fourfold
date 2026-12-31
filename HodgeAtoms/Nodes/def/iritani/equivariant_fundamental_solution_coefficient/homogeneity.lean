module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct

namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The image of a homogeneous multivariate polynomial of degree `ms` under
the algebra map to the Borel loop ring is homogeneous of loop degree `2 * ms`. -/
theorem borelLoopAlgebraMap_mem_borelLoopGrading (f : MvPolynomial Bool ℂ) (ms : ℕ)
    (hf : f.IsHomogeneous ms) :
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) f ∈
      borelLoopGrading Y (2 * ms) := by
  classical
  have hone : ∀ k : ℕ, k ≠ 0 → ((1 : BorelCohomologyRing Y ℂ) k) = 0 := by
    intro k hk
    rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hk]
  have hX : ∀ b : Bool, algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
      (MvPolynomial.X b) ∈ borelLoopGrading Y 2 := by
    intro b
    rw [mem_borelLoopGrading_iff]
    cases b with
    | false =>
      intro n k hnk
      have hval : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (MvPolynomial.X false) = Polynomial.X := by
        change (borelLoopParamCenterHom Y _ (MvPolynomial.X false)).1 = Polynomial.X
        exact borelLoopParamCenterHom_X_false Y _
      rw [hval]
      by_cases hn : n = 1
      · subst hn
        have hk : k ≠ 0 := by
          intro hk
          apply hnk
          omega
        simp only [Polynomial.coeff_X_one]
        exact hone k hk
      · simp only [Polynomial.coeff_X]
        split_ifs with h
        · exact absurd h.symm hn
        · rfl
    | true =>
      intro n k hnk
      have hval : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (MvPolynomial.X true) = Polynomial.C (borelLambda Y ℂ) := by
        change (borelLoopParamCenterHom Y _ (MvPolynomial.X true)).1 =
          Polynomial.C (borelLambda Y ℂ)
        rw [borelLoopParamCenterHom_X_true]
      rw [hval]
      by_cases hn : n = 0
      · subst hn
        have hk : k ≠ 2 := by
          intro hk
          apply hnk
          omega
        simp only [Polynomial.coeff_C]
        split_ifs with h
        · rw [← of_borelLambda_two Y ℂ, DirectSum.of_eq_of_ne _ _ _ hk]
        · exact (h trivial).elim
      · simp [Polynomial.coeff_C, hn]
  have hC : ∀ c : ℂ, algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
      (MvPolynomial.C c) ∈ borelLoopGrading Y 0 := by
    intro c
    rw [borelLoopAlgebra_algebraMap_C, mem_borelLoopGrading_iff]
    intro n k hnk
    by_cases hn : n = 0
    · subst hn
      have hk : k ≠ 0 := by
        intro hk
        apply hnk
        omega
      simp only [Polynomial.coeff_C]
      split_ifs with h
      · rw [Algebra.algebraMap_eq_smul_one, DirectSum.smul_apply, hone k hk, smul_zero]
      · exact (h trivial).elim
    · simp [Polynomial.coeff_C, hn]
  have hf_sum : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) :=
    MvPolynomial.as_sum f
  rw [hf_sum, map_sum]
  refine (borelLoopGrading Y (2 * ms)).sum_mem fun m hm => ?_
  have hdeg : (∑ a ∈ m.support, m a) = ms := by
    have h := hf (Finsupp.mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    exact h
  have haux : ∀ (s : Finset Bool) (m : Bool →₀ ℕ),
      algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (∏ a ∈ s, (MvPolynomial.X a) ^ (m a)) ∈
        borelLoopGrading Y (∑ a ∈ s, 2 * (m a)) := by
    intro s m
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, map_one]
      exact SetLike.one_mem_graded (A := borelLoopGrading Y)
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, map_mul, map_pow]
      have hpow : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (MvPolynomial.X a)) ^ (m a) ∈ borelLoopGrading Y (2 * (m a)) := by
        have h := SetLike.pow_mem_graded (m a) (hX a)
        rwa [smul_eq_mul, mul_comm] at h
      exact SetLike.mul_mem_graded hpow ih
  have hprod : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (∏ a ∈ m.support, (MvPolynomial.X a) ^ (m a)) ∈
      borelLoopGrading Y (2 * ms) := by
    have h1 := haux m.support m
    have hdeg2 : (∑ a ∈ m.support, 2 * (m a)) = 2 * ms := by
      rw [← Finset.mul_sum, hdeg]
    rwa [hdeg2] at h1
  rw [MvPolynomial.monomial_eq, map_mul]
  show algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (MvPolynomial.C (f.coeff m)) *
      algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (∏ a ∈ m.support, (MvPolynomial.X a) ^ (m a)) ∈
    borelLoopGrading Y (2 * ms)
  simpa using SetLike.mul_mem_graded (hC _) hprod

/-- A localized Borel loop whose expansion at infinity has homogeneous
coefficients of loop degree `C` is homogeneous of degree `C`. -/
theorem localizedBorelLoopDegree_of_expansionAtInfinity (v : LocalizedBorelLoopCohomology Y ℂ)
    (a : ℤ → BorelCohomologyRing Y ℂ) (C : ℤ)
    (hexp : BorelLoopExpansionAtInfinity Y ℂ v a)
    (hhom : ∀ (i : ℤ) (k : ℕ), (a i) k ≠ 0 → (k : ℤ) = C - 2 * i) :
    v ∈ localizedBorelLoopDegree Y ℂ C := by
  classical
  obtain ⟨⟨N, hN⟩, s, p, _huniq, hv, hconv⟩ := (borelLoopExpansionAtInfinity_iff Y ℂ v a).mp hexp
  obtain ⟨sval, hsval⟩ := s
  have hhom_s : ∀ t : MvPolynomial Bool ℂ,
      t ∈ Submonoid.closure {p | p ≠ 0 ∧ ∃ n, p.IsHomogeneous n} →
      ∃ n, t.IsHomogeneous n := by
    intro t ht
    induction ht using Submonoid.closure_induction with
    | mem x hx => exact hx.2
    | one => exact ⟨0, MvPolynomial.isHomogeneous_one Bool ℂ⟩
    | mul x y _ _ hx hy =>
      obtain ⟨mx, hx⟩ := hx
      obtain ⟨my, hy⟩ := hy
      exact ⟨mx + my, hx.mul hy⟩
  obtain ⟨ms, hms⟩ := hhom_s sval hsval
  have hs_mem := borelLoopAlgebraMap_mem_borelLoopGrading Y sval ms hms
  rw [mem_borelLoopGrading_iff] at hs_mem
  have hprod0 : ∀ (x y : BorelCohomologyRing Y ℂ) (e1 : ℕ) (e2 : ℤ) (k : ℕ),
      (∀ u, u ≠ e1 → x u = 0) → (∀ v : ℕ, (v : ℤ) ≠ e2 → y v = 0) →
      (k : ℤ) ≠ (e1 : ℤ) + e2 → (x * y) k = 0 := by
    intro x y e1 e2 k hx hy hk
    have hx_eq : x = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type))
        e1 (x e1) := by
      apply DFinsupp.ext
      intro u
      by_cases hu : u = e1
      · subst hu
        simp
      · rw [hx u hu, DirectSum.of_eq_of_ne _ _ _ hu]
    by_cases he2 : (0 : ℤ) ≤ e2
    · have hy_eq : y = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type))
          e2.toNat (y e2.toNat) := by
        apply DFinsupp.ext
        intro v
        by_cases hv : v = e2.toNat
        · subst hv
          simp
        · have hvi : (v : ℤ) ≠ e2 := by
            intro hvi
            apply hv
            have h1 : e2.toNat = v := by
              have h2 : (e2.toNat : ℤ) = e2 := Int.toNat_of_nonneg he2
              omega
            omega
          rw [hy v hvi, DirectSum.of_eq_of_ne _ _ _ hv]
      rw [hx_eq, hy_eq, DirectSum.of_mul_of]
      apply DirectSum.of_eq_of_ne
      intro hkk
      apply hk
      have h2 : (e2.toNat : ℤ) = e2 := Int.toNat_of_nonneg he2
      omega
    · have hy0 : y = 0 := by
        apply DFinsupp.ext
        intro v
        have hvi : (v : ℤ) ≠ e2 := by
          have hv0 : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
          omega
        rw [hy v hvi]
        rfl
      rw [hy0, mul_zero]
      rfl
  have hp_coeff : ∀ (i : ℕ) (k : ℕ), (k : ℤ) ≠ C + 2 * (ms : ℤ) - 2 * (i : ℤ) →
      (p.coeff i) k = 0 := by
    intro i k hk
    have hci := hconv (i : ℤ)
    rw [if_pos (Int.natCast_nonneg i), Int.toNat_natCast] at hci
    have hcomp := congrArg (fun x : BorelCohomologyRing Y ℂ => x k) hci
    rw [← hcomp]
    show (∑ j ∈ (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) sval).support,
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) sval).coeff j) *
          a ((i : ℤ) - (j : ℤ))) k = 0
    rw [DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hsj : ∀ u, u ≠ 2 * ms - 2 * j → ((algebraMap (MvPolynomial Bool ℂ)
        (BorelLoopCohomologyRing Y ℂ) sval).coeff j) u = 0 := by
      intro u hu
      by_cases hj : 2 * j ≤ 2 * ms
      · have hne : u + 2 * j ≠ 2 * ms := by
          intro h1
          apply hu
          omega
        exact hs_mem j u hne
      · have hne : u + 2 * j ≠ 2 * ms := by omega
        exact hs_mem j u hne
    have haj : ∀ v : ℕ, (v : ℤ) ≠ C - 2 * ((i : ℤ) - (j : ℤ)) → a ((i : ℤ) - (j : ℤ)) v = 0 := by
      intro v hv
      have := hhom ((i : ℤ) - (j : ℤ)) v
      by_cases hav : a ((i : ℤ) - (j : ℤ)) v = 0
      · exact hav
      · exact absurd (this hav) hv
    by_cases hj : 2 * j ≤ 2 * ms
    · have hkj : (k : ℤ) ≠ ((2 * ms - 2 * j : ℕ) : ℤ) + (C - 2 * ((i : ℤ) - (j : ℤ))) := by
        intro hkj
        apply hk
        have hcast : (((2 * ms - 2 * j : ℕ) : ℤ)) = 2 * (ms : ℤ) - 2 * (j : ℤ) := by
          omega
        rw [hcast] at hkj
        linarith
      exact hprod0 _ _ (2 * ms - 2 * j) (C - 2 * ((i : ℤ) - (j : ℤ))) k hsj haj hkj
    · have hsj0 : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) sval).coeff j) = 0 := by
        ext u
        exact hs_mem j u (by omega)
      rw [hsj0, zero_mul]
      rfl
  by_cases hC : (0 : ℤ) ≤ C + 2 * (ms : ℤ)
  · have hp_mem : p ∈ borelLoopGrading Y (C + 2 * (ms : ℤ)).toNat := by
      rw [mem_borelLoopGrading_iff]
      intro n k hnk
      apply hp_coeff n k
      intro hk
      apply hnk
      have hN : ((C + 2 * (ms : ℤ)).toNat : ℤ) = C + 2 * (ms : ℤ) :=
        Int.toNat_of_nonneg hC
      omega
    refine Submodule.subset_span ⟨p, (C + 2 * (ms : ℤ)).toNat, ⟨sval, hsval⟩, ms, hp_mem, hms, ?_, hv⟩
    have hN : ((C + 2 * (ms : ℤ)).toNat : ℤ) = C + 2 * (ms : ℤ) :=
      Int.toNat_of_nonneg hC
    omega
  · have hp0 : p = 0 := by
      apply Polynomial.ext
      intro i
      simp only [Polynomial.coeff_zero]
      apply DFinsupp.ext
      intro k
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      have hneg : C + 2 * (ms : ℤ) < 0 := by omega
      exact hp_coeff i k (by omega)
    rw [hp0, TensorProduct.tmul_zero] at hv
    rw [hv]
    exact (localizedBorelLoopDegree Y ℂ C).zero_mem


/-- Scalar multiplication by a homogeneous parameter polynomial shifts the
localized loop degree by twice the polynomial degree. -/
theorem localizedBorelLoopDegree_algebraMap_smul (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (a : MvPolynomial Bool ℂ) (ms : ℕ)
    (ha : a.IsHomogeneous ms) (W : ℤ) (v : LocalizedBorelLoopCohomology Y ℂ)
    (hv : v ∈ localizedBorelLoopDegree Y ℂ W) :
    (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) a) • v ∈
      localizedBorelLoopDegree Y ℂ (W + 2 * (ms : ℤ)) := by
  classical
  have hgen : ∀ (s : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n, p.IsHomogeneous n})
      (ms' : ℕ) (hs' : s.val.IsHomogeneous ms') (n' : ℕ)
      (p : BorelLoopCohomologyRing Y ℂ) (hp : p ∈ borelLoopGrading Y n'),
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) a) •
          (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p) ∈
        localizedBorelLoopDegree Y ℂ ((n' : ℤ) - 2 * (ms' : ℤ) + 2 * (ms : ℤ)) := by
    intro s ms' hs' n' p hp
    have heq : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) a) •
          (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p) =
        Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ]
          (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) a * p) := by
      haveI : IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (LocalizedBorelLoopCohomology Y ℂ) :=
        inferInstanceAs (IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (HomogeneousParameterLocalization ℂ ⊗[MvPolynomial Bool ℂ]
            BorelLoopCohomologyRing Y ℂ))
      rw [IsScalarTower.algebraMap_smul, ← TensorProduct.tmul_smul, Algebra.smul_def]
    rw [heq]
    refine Submodule.subset_span ⟨algebraMap (MvPolynomial Bool ℂ)
      (BorelLoopCohomologyRing Y ℂ) a * p, n' + 2 * ms, s, ms', ?_, hs', ?_, rfl⟩
    · have hmul := SetLike.mul_mem_graded
        (borelLoopAlgebraMap_mem_borelLoopGrading Y a ms ha) hp
      rwa [add_comm] at hmul
    · push_cast
      ring
  rw [localizedBorelLoopDegree_eq_span Y ℂ W] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n', s, ms', hp, hs', hdeg, rfl⟩ := hx
    have h1 := hgen s ms' hs' n' p hp
    have h2 : (n' : ℤ) - 2 * (ms' : ℤ) + 2 * (ms : ℤ) = W + 2 * (ms : ℤ) := by
      linarith [hdeg]
    rwa [h2] at h1
  | zero =>
    rw [smul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [smul_add]
    exact add_mem ihx ihy
  | smul r x _ ih =>
    rw [smul_comm]
    exact Submodule.smul_mem _ r ih

/-- Scalar multiplication by the reciprocal of a homogeneous denominator
shifts the localized loop degree down by twice the denominator degree. -/
theorem localizedBorelLoopDegree_mk_smul (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (s : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n, p.IsHomogeneous n})
    (ms : ℕ) (hs : s.val.IsHomogeneous ms) (W : ℤ) (v : LocalizedBorelLoopCohomology Y ℂ)
    (hv : v ∈ localizedBorelLoopDegree Y ℂ W) :
    (Localization.mk 1 s) • v ∈ localizedBorelLoopDegree Y ℂ (W - 2 * (ms : ℤ)) := by
  classical
  have hgen : ∀ (s' : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n, p.IsHomogeneous n})
      (ms' : ℕ) (hs' : s'.val.IsHomogeneous ms') (n' : ℕ)
      (p : BorelLoopCohomologyRing Y ℂ) (hp : p ∈ borelLoopGrading Y n'),
      (Localization.mk 1 s) • (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p) ∈
        localizedBorelLoopDegree Y ℂ ((n' : ℤ) - 2 * (ms' : ℤ) - 2 * (ms : ℤ)) := by
    intro s' ms' hs' n' p hp
    have heq : (Localization.mk 1 s) • (Localization.mk 1 s' ⊗ₜ[MvPolynomial Bool ℂ] p) =
        Localization.mk 1 (s * s') ⊗ₜ[MvPolynomial Bool ℂ] p := by
      change ((Localization.mk 1 s) • Localization.mk 1 s') ⊗ₜ[MvPolynomial Bool ℂ] p =
        Localization.mk 1 (s * s') ⊗ₜ[MvPolynomial Bool ℂ] p
      rw [smul_eq_mul]
      simp only [Localization.mk_eq_mk'_apply, ← IsLocalization.mk'_mul, one_mul]
    rw [heq]
    refine Submodule.subset_span ⟨p, n', s * s', ms + ms', hp, ?_, ?_, rfl⟩
    · have h1 : (s * s').val = s.val * s'.val := rfl
      rw [h1]
      exact hs.mul hs'
    · push_cast
      ring
  rw [localizedBorelLoopDegree_eq_span Y ℂ W] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n', s', ms', hp, hs', hdeg, rfl⟩ := hx
    have h1 := hgen s' ms' hs' n' p hp
    have h2 : (n' : ℤ) - 2 * (ms' : ℤ) - 2 * (ms : ℤ) = W - 2 * (ms : ℤ) := by
      linarith [hdeg]
    rwa [h2] at h1
  | zero =>
    rw [smul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [smul_add]
    exact add_mem ihx ihy
  | smul r x _ ih =>
    rw [smul_comm]
    exact Submodule.smul_mem _ r ih

end HodgeAtoms
