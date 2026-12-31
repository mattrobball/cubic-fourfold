module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Topology.Homotopy.Contractible

/-! Polynomial facts about a smooth cubic form `F` in six variables: its partial derivatives have
no common nonzero zero on `F = 0`, none of them vanishes, and its dehomogenization at `x₀ = 1`
has total degree three and divides no nonzero form of degree at most two. -/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a smooth cubic fourfold `F = 0`, every nonzero zero `v` of `F` has a nonzero partial
derivative `∂_k F (v) ≠ 0`. -/
@[blueprint "incidence_correlator_count_smooth_cubic_pderiv_ne"]
lemma smoothCubic_exists_pderiv_ne
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    ∀ v : Fin 6 → ℂ, v ≠ 0 → MvPolynomial.eval v F = 0 →
      ∃ k : Fin 6, MvPolynomial.eval v (MvPolynomial.pderiv k F) ≠ 0 := by
  classical
  have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
  intro v hv hFv
  obtain ⟨s, hvs⟩ : ∃ s : Fin 6, v s ≠ 0 := Function.ne_iff.mp hv
  have hJac := (cubic_chart_dehomog_prime_and_jacobian F hF hhom hSmooth s).2
  let a : Fin 5 → ℂ := fun i => v (s.succAbove i) / v s
  have hEval : ∀ (d : ℕ) (G : MvPolynomial (Fin 6) ℂ), G.IsHomogeneous d →
      MvPolynomial.eval a (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) G) =
        (v s)⁻¹ ^ d * MvPolynomial.eval v G := by
    intro d G hG
    have h1 : MvPolynomial.eval a
        (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) G) =
        MvPolynomial.eval (fun k => (v s)⁻¹ * v k) G := by
      change ((MvPolynomial.aeval a).comp
        (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X))) G =
        MvPolynomial.aeval (fun k => (v s)⁻¹ * v k) G
      congr 1; apply MvPolynomial.algHom_ext; intro k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      by_cases hk : k = s
      · subst hk; simp [Fin.insertNth_apply_same, inv_mul_cancel₀ hvs]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [a, Fin.insertNth_apply_succAbove, div_eq_inv_mul]
    rw [h1]
    exact hG.eval_smul (v s)⁻¹ v
  by_contra hAll
  push_neg at hAll
  have hZero : a ∈ MvPolynomial.zeroLocus ℂ
      (Ideal.span (insert (MvPolynomial.aeval (Fin.insertNth s 1 MvPolynomial.X) F)
        (Set.range (fun k : Fin 6 =>
          MvPolynomial.aeval (Fin.insertNth s 1 MvPolynomial.X) (MvPolynomial.pderiv k F)))) :
        Ideal (MvPolynomial (Fin 5) ℂ)) := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have hmem : p ∈ Ideal.comap (MvPolynomial.aeval a).toRingHom ⊥ := by
      revert p hp
      rw [← SetLike.le_def, Ideal.span_le]
      rintro q (rfl | ⟨k, rfl⟩)
      · change MvPolynomial.eval a _ = 0
        rw [hEval 3 F hhomF, hFv, mul_zero]
      · change MvPolynomial.eval a _ = 0
        have hhomD : (MvPolynomial.pderiv k F).IsHomogeneous 2 := by
          intro d hd
          rw [MvPolynomial.coeff_pderiv] at hd
          have hd' : F.coeff (d + Finsupp.single k 1) ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hd; exact hd rfl
          have h3 := hhomF hd'
          simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h3 ⊢
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl] at h3
          omega
        rw [hEval 2 _ hhomD, hAll k, mul_zero]
    exact hmem
  rw [hJac] at hZero
  have h1 := (MvPolynomial.mem_zeroLocus_iff.mp hZero) 1 trivial
  simp at h1

/-- The dehomogenization `F(1, x₁, …, x₅)` of a smooth cubic form has total degree three. -/
@[blueprint "incidence_correlator_count_smooth_cubic_dehomog_degree"]
lemma smoothCubic_dehomog0_totalDegree
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    (MvPolynomial.aeval (Fin.insertNth (0 : Fin 6) (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) F).totalDegree = 3 := by
  classical
  have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
  have hNoSing := smoothCubic_exists_pderiv_ne F hF hhom hSmooth
  let dehomog0 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.aeval (Fin.insertNth (0 : Fin 6) (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X)
  let f : MvPolynomial (Fin 5) ℂ := dehomog0 F
  show f.totalDegree = 3
  have hle : f.totalDegree ≤ 3 := by
    refine Finset.sup_le fun m hm => ?_
    -- Every monomial of `f` comes from a degree-3 monomial of `F` with `X 0 ↦ 1`, so deg `≤ 3`.
    by_contra hgt
    push Not at hgt
    have h0 : f.coeff m = 0 := by
      have : f = ∑ d ∈ F.support, MvPolynomial.C (F.coeff d) *
          ∏ i : Fin 5, (MvPolynomial.X i) ^ (d (Fin.succ i)) := by
        dsimp only [f, dehomog0]
        conv_lhs => rw [F.as_sum, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        congr 1
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          map_prod, Fin.prod_univ_succ]
        simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [this, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have h3 : ∑ k : Fin 6, d k = 3 := by
        rw [← Finset.sum_subset (Finset.subset_univ d.support)
          (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
        exact (hhomF.degree_eq_sum_deg_support hd).symm
      have hprod : (∏ i : Fin 5, (MvPolynomial.X i : MvPolynomial (Fin 5) ℂ) ^ (d (Fin.succ i))) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => d (Fin.succ i))) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        simp
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      subst heq
      have hsum : (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => d (Fin.succ i))).sum (fun _ k => k) ≤ 3 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [Fin.sum_univ_succ] at h3
        change ∑ i : Fin 5, d (Fin.succ i) ≤ 3
        omega
      omega
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  by_contra hne
  have hlt : f.totalDegree < 3 := lt_of_le_of_ne hle hne
  -- Every monomial in `F.support` has `d 0 ≥ 1`, so `X 0 ∣ F`!
  have hd0 : ∀ d ∈ F.support, 1 ≤ d 0 := by
    intro d hd
    by_contra h0
    have hd00 : d 0 = 0 := by omega
    let m : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (Fin.succ i))
    have hdegm : m.sum (fun _ k => k) = 3 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have h3 : ∑ k : Fin 6, d k = 3 := by
        rw [← Finset.sum_subset (Finset.subset_univ d.support)
          (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
        exact (hhomF.degree_eq_sum_deg_support hd).symm
      rw [Fin.sum_univ_succ, hd00, zero_add] at h3
      simpa [m] using h3
    have hcoeff : f.coeff m = F.coeff d := by
      have hf_sum : f = ∑ d' ∈ F.support, MvPolynomial.C (F.coeff d') *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => d' (Fin.succ i))) 1 := by
        dsimp only [f, dehomog0]
        conv_lhs => rw [F.as_sum, map_sum]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          map_prod, Fin.prod_univ_succ]
        simp only [map_pow, MvPolynomial.aeval_X, Fin.insertNth_apply_same, one_pow, one_mul,
          Fin.insertNth_apply_succAbove]
        congr 1
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        simp
      rw [hf_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
      · rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro d' hd' hne'
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hne'
        ext k
        induction k using Fin.cases with
        | zero =>
          have h3 : ∑ j : Fin 6, d' j = 3 := by
            rw [← Finset.sum_subset (Finset.subset_univ d'.support)
              (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
            exact (hhomF.degree_eq_sum_deg_support hd').symm
          rw [Fin.sum_univ_succ] at h3
          have hrest : ∑ i : Fin 5, d' (Fin.succ i) = 3 := by
            have h1 : ∀ i : Fin 5, d' (Fin.succ i) = d (Fin.succ i) := fun i => by
              simpa [m] using congrFun (congrArg DFunLike.coe heq) i
            simp_rw [h1]
            have h3d : ∑ j : Fin 6, d j = 3 := by
              rw [← Finset.sum_subset (Finset.subset_univ d.support)
                (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
              exact (hhomF.degree_eq_sum_deg_support hd).symm
            rw [Fin.sum_univ_succ, hd00, zero_add] at h3d; exact h3d
          omega
        | succ i =>
          simpa [m] using congrFun (congrArg DFunLike.coe heq) i
      · intro hnd; exact absurd hd hnd
    have hm_supp : m ∈ f.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; exact MvPolynomial.mem_support_iff.mp hd
    have hle' := MvPolynomial.le_totalDegree hm_supp
    omega
  -- Write `F = X 0 * Q` with `Q` homogeneous of degree 2.
  let Q : MvPolynomial (Fin 6) ℂ :=
    ∑ d ∈ F.support, MvPolynomial.monomial (d - Finsupp.single 0 1) (F.coeff d)
  have hFQ : F = MvPolynomial.X 0 * Q := by
    conv_lhs => rw [F.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    apply congrArg (fun m => MvPolynomial.monomial m (F.coeff d))
    ext k
    by_cases hk : k = 0
    · subst hk
      have h1 := hd0 d hd
      simp [Finsupp.single_apply, Finsupp.tsub_apply]; omega
    · simp [Finsupp.single_apply, Finsupp.tsub_apply, hk]
  -- Find a nonzero `v ∈ ℂ⁶` with `v 0 = 0` and `eval v Q = 0`!
  let P2 : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C (fun k : Fin 6 =>
      if k = 1 then 1 else if k = 2 then Polynomial.X else 0) Q
  obtain ⟨v, hv_ne, hv0, hvQ⟩ : ∃ v : Fin 6 → ℂ, v ≠ 0 ∧ v 0 = 0 ∧ MvPolynomial.eval v Q = 0 := by
    by_cases hdeg : P2.degree = 0
    · -- `P2` is a nonzero constant, so `eval (Pi.single 2 1) Q = 0` (since `Q` has degree 2 and `P2` has no `X^2` term!).
      refine ⟨Pi.single 2 1, fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h 2), by simp, ?_⟩
      -- Since `Q` is homogeneous of degree 2, `eval (e_1 + t e_2) Q = a + b t + c t^2` with `c = eval e_2 Q`.
      -- Wait: `P2.coeff 2 = 0` since `P2.degree = 0`, and `eval (0, 1, t, 0, 0, 0) Q = P2.eval t`!
      have hQhom : Q.IsHomogeneous 2 := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
        intro m hm
        rw [MvPolynomial.coeff_monomial] at hm
        split_ifs at hm with hdm
        · subst hdm
          have h3 : ∑ j : Fin 6, d j = 3 := by
            rw [← Finset.sum_subset (Finset.subset_univ d.support)
              (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
            exact (hhomF.degree_eq_sum_deg_support hd).symm
          have h1 := hd0 d hd
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rw [Fin.sum_univ_succ] at h3 ⊢
          have hsub : ∀ i : Fin 5, (d - Finsupp.single (0 : Fin 6) (1 : ℕ)) (Fin.succ i) = d (Fin.succ i) :=
            fun i => by simp [Finsupp.tsub_apply, Finsupp.single_apply, Fin.succ_ne_zero]
          simp_rw [hsub]
          simp [Finsupp.tsub_apply, Finsupp.single_apply]; omega
        · exact absurd rfl hm
      have hEvalP2 : ∀ t : ℂ, P2.eval t =
          MvPolynomial.eval (fun k : Fin 6 => if k = 1 then 1 else if k = 2 then t else 0) Q := by
        intro t
        change (Polynomial.evalRingHom t) P2 = _
        dsimp only [P2]
        rw [MvPolynomial.hom_eval₂]
        change MvPolynomial.eval₂ _ _ Q = MvPolynomial.eval₂ (RingHom.id ℂ) _ Q
        have hf : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
        have hg : (fun k : Fin 6 => (Polynomial.evalRingHom t)
            (if k = 1 then 1 else if k = 2 then Polynomial.X else 0)) =
            (fun k : Fin 6 => if k = 1 then 1 else if k = 2 then t else 0) := by
          funext k; split_ifs <;> simp
        rw [hf, hg]
      let R2 : Polynomial ℂ :=
        MvPolynomial.eval₂ Polynomial.C (fun k : Fin 6 =>
          if k = 1 then Polynomial.X else if k = 2 then 1 else 0) Q
      have hc : P2 = Polynomial.C (P2.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg
      set c := P2.coeff 0
      have hR2 : R2 = Polynomial.C c * Polynomial.X ^ 2 := by
        rw [← sub_eq_zero]
        by_contra hne
        have hfin : ((R2 - Polynomial.C c * Polynomial.X ^ 2).roots.toFinset : Set ℂ).Finite :=
          Finset.finite_toSet _
        obtain ⟨s, hs0, hsnr⟩ : ∃ s : ℂ, s ≠ 0 ∧ s ∉ ((R2 - Polynomial.C c * Polynomial.X ^ 2).roots.toFinset : Set ℂ) := by
          obtain ⟨s, hs⟩ := (Set.infinite_univ.sdiff (hfin.union (Set.finite_singleton 0))).nonempty
          exact ⟨s, fun h => hs.2 (Or.inr h), fun h => hs.2 (Or.inl h)⟩
        have hEvalR : R2.eval s = MvPolynomial.eval (fun k : Fin 6 => if k = 1 then s else if k = 2 then 1 else 0) Q := by
          change (Polynomial.evalRingHom s) R2 = _
          dsimp only [R2]
          rw [MvPolynomial.hom_eval₂]
          change MvPolynomial.eval₂ _ _ Q = MvPolynomial.eval₂ (RingHom.id ℂ) _ Q
          have hf : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id ℂ := by ext c'; simp
          have hg : (fun k : Fin 6 => (Polynomial.evalRingHom s)
              (if k = 1 then Polynomial.X else if k = 2 then 1 else 0)) =
              (fun k : Fin 6 => if k = 1 then s else if k = 2 then 1 else 0) := by
            funext k; split_ifs <;> simp
          rw [hf, hg]
        have hScale : (fun k : Fin 6 => if k = 1 then s else if k = 2 then 1 else 0) =
            s • (fun k : Fin 6 => if k = 1 then 1 else if k = 2 then s⁻¹ else 0) := by
          funext k; by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h1, h2, mul_inv_cancel₀ hs0]
        have hVal : (R2 - Polynomial.C c * Polynomial.X ^ 2).eval s = 0 := by
          rw [Polynomial.eval_sub, hEvalR, hScale, hQhom.eval_smul, ← hEvalP2 s⁻¹, hc,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, mul_comm, sub_self]
        exact hsnr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hVal))
      have h0 := congrArg (Polynomial.eval 0) hR2
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h0
      have hR0 : R2.eval 0 = MvPolynomial.eval (Pi.single 2 1) Q := by
        change (Polynomial.evalRingHom (0 : ℂ)) R2 = _
        dsimp only [R2]
        rw [MvPolynomial.hom_eval₂]
        change MvPolynomial.eval₂ _ _ Q = MvPolynomial.eval₂ (RingHom.id ℂ) _ Q
        have hf : (Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C = RingHom.id ℂ := by ext c'; simp
        have hg : (fun k : Fin 6 => (Polynomial.evalRingHom (0 : ℂ))
            (if k = 1 then Polynomial.X else if k = 2 then 1 else 0)) = Pi.single 2 1 := by
          funext k; fin_cases k <;> simp [Pi.single_apply]
        rw [hf, hg]
      rw [← hR0, h0]
    · by_cases hP0 : P2 = 0
      · refine ⟨Pi.single 1 1, fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h 1), by simp, ?_⟩
        have h0 : P2.eval 0 = MvPolynomial.eval (Pi.single 1 1) Q := by
          change (Polynomial.evalRingHom (0 : ℂ)) P2 = _
          dsimp only [P2]
          rw [MvPolynomial.hom_eval₂]
          change MvPolynomial.eval₂ _ _ Q = MvPolynomial.eval₂ (RingHom.id ℂ) _ Q
          have hf : (Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C = RingHom.id ℂ := by ext c'; simp
          have hg : (fun k : Fin 6 => (Polynomial.evalRingHom (0 : ℂ))
              (if k = 1 then 1 else if k = 2 then Polynomial.X else 0)) = Pi.single 1 1 := by
            funext k; fin_cases k <;> simp [Pi.single_apply]
          rw [hf, hg]
        rw [← h0, hP0, Polynomial.eval_zero]
      · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P2 hdeg
        let v : Fin 6 → ℂ := fun k => if k = 1 then 1 else if k = 2 then t else 0
        refine ⟨v, fun h => one_ne_zero (α := ℂ) (by simpa [v] using congrFun h 1), by simp [v], ?_⟩
        have hEv : P2.eval t = MvPolynomial.eval v Q := by
          change (Polynomial.evalRingHom t) P2 = _
          dsimp only [P2]
          rw [MvPolynomial.hom_eval₂]
          change MvPolynomial.eval₂ _ _ Q = MvPolynomial.eval₂ (RingHom.id ℂ) _ Q
          have hf : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext c'; simp
          have hg : (fun k : Fin 6 => (Polynomial.evalRingHom t)
              (if k = 1 then 1 else if k = 2 then Polynomial.X else 0)) = v := by
            funext k; dsimp only [v]; split_ifs <;> simp
          rw [hf, hg]
        rw [← hEv]; exact ht
  obtain ⟨k, hk⟩ := hNoSing v hv_ne (by rw [hFQ, map_mul, MvPolynomial.eval_X, hv0, zero_mul])
  rw [hFQ, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X, hv0, hvQ,
    mul_zero, zero_mul, add_zero] at hk
  exact hk rfl

/-- A nonzero form `G` of degree at most two does not dehomogenize (at `x₀ = 1`) into the ideal
generated by the dehomogenization of a smooth cubic form `F`. -/
@[blueprint "incidence_correlator_count_smooth_cubic_dehomog_not_mem"]
lemma smoothCubic_dehomog0_notMem
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    ∀ (G : MvPolynomial (Fin 6) ℂ) (d : ℕ), G.IsHomogeneous d → d ≤ 2 → G ≠ 0 →
      MvPolynomial.aeval (Fin.insertNth (0 : Fin 6) (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) G ∉
        Ideal.span ({MvPolynomial.aeval (Fin.insertNth (0 : Fin 6) (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) F} : Set (MvPolynomial (Fin 5) ℂ)) := by
  classical
  have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
  let dehomog0 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.aeval (Fin.insertNth (0 : Fin 6) (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X)
  let f : MvPolynomial (Fin 5) ℂ := dehomog0 F
  have hf_deg : f.totalDegree = 3 := smoothCubic_dehomog0_totalDegree F hF hhom hSmooth
  show ∀ (G : MvPolynomial (Fin 6) ℂ) (d : ℕ), G.IsHomogeneous d → d ≤ 2 →
      G ≠ 0 → dehomog0 G ∉ Ideal.span ({f} : Set (MvPolynomial (Fin 5) ℂ))
  intro G d hG hd hGne hmem
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero] at hq
    -- `dehomog0 G = 0` for homogeneous `G` implies `G = 0`!
    apply hGne
    have hEval0 : ∀ a : Fin 5 → ℂ, MvPolynomial.eval (Fin.insertNth 0 1 a) G = 0 := fun a => by
      have := congrArg (MvPolynomial.eval a) hq
      rw [map_zero] at this
      have heq : MvPolynomial.eval a (dehomog0 G) = MvPolynomial.eval (Fin.insertNth 0 1 a) G := by
        change ((MvPolynomial.aeval a).comp dehomog0) G = MvPolynomial.aeval _ G
        congr 1; apply MvPolynomial.algHom_ext; intro k
        simp only [AlgHom.comp_apply, dehomog0, MvPolynomial.aeval_X]
        induction k using Fin.cases with
        | zero => simp [Fin.insertNth_apply_same]
        | succ i => simp [Fin.insertNth_apply_succAbove]
      rwa [heq] at this
    have hEvalAll : ∀ v : Fin 6 → ℂ, MvPolynomial.eval v G = 0 := by
      -- For `v 0 ≠ 0`, scale by `(v 0)⁻¹`; for `v 0 = 0`, polynomial in `t ↦ eval (Function.update v 0 t) G` vanishes for all `t ≠ 0`!
      intro v
      let P1 : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
        (fun k : Fin 6 => if k = 0 then Polynomial.X else Polynomial.C (v k)) G
      have hP1 : ∀ t : ℂ, P1.eval t = MvPolynomial.eval (Function.update v 0 t) G := fun t => by
        change (Polynomial.evalRingHom t) P1 = _
        dsimp only [P1]
        rw [MvPolynomial.hom_eval₂]
        change MvPolynomial.eval₂ _ _ G = MvPolynomial.eval₂ (RingHom.id ℂ) _ G
        congr 1
        · ext c; simp
        · funext k; by_cases hk : k = 0 <;> simp [hk]
      have hP1_zero : P1 = 0 := by
        by_contra hne
        have hfin : (P1.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
        obtain ⟨t, ht0, htnr⟩ : ∃ t : ℂ, t ≠ 0 ∧ t ∉ (P1.roots.toFinset : Set ℂ) := by
          obtain ⟨t, ht⟩ := (Set.infinite_univ.diff (hfin.union (Set.finite_singleton 0))).nonempty
          exact ⟨t, fun h => ht.2 (Or.inr h), fun h => ht.2 (Or.inl h)⟩
        have hrt : P1.eval t = 0 := by
          rw [hP1 t]
          have hsc := hG.eval_smul t (Fin.insertNth 0 1 (fun i : Fin 5 => v (Fin.succ i) / t))
          have hvec : t • Fin.insertNth (0 : Fin 6) (1 : ℂ) (fun i : Fin 5 => v (Fin.succ i) / t) =
              Function.update v 0 t := by
            funext k
            induction k using Fin.cases with
            | zero => simp [Fin.insertNth_apply_same]
            | succ i => simp [Fin.insertNth_apply_succAbove, mul_div_cancel₀ _ ht0]
          rw [hvec, hEval0, mul_zero] at hsc
          exact hsc
        exact htnr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hrt))
      have h0 := congrArg (Polynomial.eval (v 0)) hP1_zero
      rw [hP1 (v 0), Function.update_eq_self, Polynomial.eval_zero] at h0
      exact h0
    exact MvPolynomial.funext hEvalAll
  · -- `dehomog0 G = f * q` with `q ≠ 0` has `totalDegree = totalDegree f + totalDegree q ≥ 3 > 2`, contradiction!
    -- Wait: over a domain `ℂ`, `totalDegree (f * q) = totalDegree f + totalDegree q`!
    have hDegG : (dehomog0 G).totalDegree ≤ d := by
      refine Finset.sup_le fun m hm => ?_
      by_contra hgt
      push Not at hgt
      have h0 : (dehomog0 G).coeff m = 0 := by
        have hsum : dehomog0 G = ∑ e ∈ G.support, MvPolynomial.C (G.coeff e) *
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => e (Fin.succ i))) 1 := by
          dsimp only [dehomog0]
          conv_lhs => rw [G.as_sum, map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            map_prod, Fin.prod_univ_succ]
          simp only [map_pow, MvPolynomial.aeval_X, Fin.insertNth_apply_same, one_pow, one_mul,
            Fin.insertNth_apply_succAbove]
          congr 1
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          simp
        rw [hsum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
        intro heq; subst heq
        have hd' : ∑ k : Fin 6, e k = d := by
          rw [← Finset.sum_subset (Finset.subset_univ e.support)
            (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
          exact (hG.degree_eq_sum_deg_support he).symm
        rw [Fin.sum_univ_succ] at hd'
        have : (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => e (Fin.succ i))).sum (fun _ k => k) ≤ d := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          change ∑ i : Fin 5, e (Fin.succ i) ≤ d
          omega
        omega
      exact (MvPolynomial.mem_support_iff.mp hm) h0
    have hMulDeg : (f * q).totalDegree = f.totalDegree + q.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain (by intro h; rw [h, MvPolynomial.totalDegree_zero] at hf_deg; omega) hq0
    rw [hq, hMulDeg, hf_deg] at hDegG
    omega

/-- No partial derivative of a smooth cubic form vanishes identically. -/
@[blueprint "incidence_correlator_count_smooth_cubic_pderiv_nonzero"]
lemma smoothCubic_pderiv_ne_zero
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    ∀ k : Fin 6, MvPolynomial.pderiv k F ≠ 0 := by
  classical
  have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
  have hNoSing := smoothCubic_exists_pderiv_ne F hF hhom hSmooth
  intro k h0
  have hNoK : ∀ d ∈ F.support, d k = 0 := by
    intro d hd
    by_contra hne
    have h1 : (MvPolynomial.pderiv k F).coeff (d - Finsupp.single k 1) ≠ 0 := by
      rw [MvPolynomial.coeff_pderiv]
      have hadd : d - Finsupp.single k 1 + Finsupp.single k 1 = d := by
        ext j; by_cases hj : j = k <;> simp [hj]; omega
      rw [hadd]
      have hcoeff : F.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hnat : ((((d - Finsupp.single k 1 : Fin 6 →₀ ℕ) k : ℕ) + 1 : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact mul_ne_zero hcoeff (by simpa [Finsupp.tsub_apply] using hnat)
    rw [h0, MvPolynomial.coeff_zero] at h1
    exact h1 rfl
  let ek : Fin 6 → ℂ := Pi.single k 1
  have hekNe : ek ≠ 0 := fun h => one_ne_zero (α := ℂ) (by simpa [ek] using congrFun h k)
  have hFek : MvPolynomial.eval ek F = 0 := by
    rw [F.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [MvPolynomial.eval_monomial]
    have h3 : ∑ j : Fin 6, d j = 3 := by
      rw [← Finset.sum_subset (Finset.subset_univ d.support)
        (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
      exact (hhomF.degree_eq_sum_deg_support hd).symm
    obtain ⟨j, hjk, hdj⟩ : ∃ j : Fin 6, j ≠ k ∧ 0 < d j := by
      by_contra hall; push Not at hall
      have : ∑ j : Fin 6, d j = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases hjk : j = k
        · subst hjk; exact hNoK d hd
        · exact Nat.eq_zero_of_le_zero (hall j hjk)
      omega
    have hprod0 : (d.prod fun i n => ek i ^ n) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [ek, Pi.single_eq_of_ne hjk, zero_pow (Nat.ne_of_gt hdj)]
    rw [hprod0, mul_zero]
  obtain ⟨m, hm⟩ := hNoSing ek hekNe hFek
  apply hm
  rw [(MvPolynomial.pderiv m F).as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [MvPolynomial.eval_monomial]
  have hd' : d + Finsupp.single m 1 ∈ F.support := by
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    rw [MvPolynomial.coeff_pderiv] at hd
    intro h0'; rw [h0', zero_mul] at hd; exact hd rfl
  have hdk : d k = 0 := by
    have := hNoK (d + Finsupp.single m 1) hd'
    simp only [Finsupp.coe_add, Pi.add_apply] at this; omega
  have h2 : ∑ j : Fin 6, d j = 2 := by
    have h3 : ∑ j : Fin 6, (d + Finsupp.single m (1 : ℕ)) j = 3 := by
      rw [← Finset.sum_subset (Finset.subset_univ (d + Finsupp.single m (1 : ℕ)).support)
        (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
      exact (hhomF.degree_eq_sum_deg_support hd').symm
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h3
    omega
  obtain ⟨j, hjk, hdj⟩ : ∃ j : Fin 6, j ≠ k ∧ 0 < d j := by
    by_contra hall; push Not at hall
    have : ∑ j : Fin 6, d j = 0 := Finset.sum_eq_zero fun j _ => by
      by_cases hjk : j = k
      · subst hjk; exact hdk
      · exact Nat.eq_zero_of_le_zero (hall j hjk)
    omega
  have hprod0 : (d.prod fun i n => ek i ^ n) = 0 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [ek, Pi.single_eq_of_ne hjk, zero_pow (Nat.ne_of_gt hdj)]
  rw [hprod0, mul_zero]

end HodgeAtoms.IncidenceChowClass

end

end
