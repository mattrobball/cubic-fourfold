module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_support
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
The scalar ring `ℂ[z]((a))` of the blowup, read as Laurent series in `a` with coefficients in
`ℂ[z, z⁻¹]`.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Reading off the coefficients of `z ^ i * a ^ k` is an algebra homomorphism from the scalar ring of
the blowup to Laurent series in `a` over Laurent polynomials in `z`. -/
theorem blowupLaurent_toLoopSeries_exists (r : ℤ) :
    letI := (blowupLaurent ℂ r).2.1
    letI := (blowupLaurent ℂ r).2.2.1
    ∃ f : (blowupLaurent ℂ r).1 →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ),
      ∀ u k (z : ℤ), ((f u).coeff k).coeff z =
        if 0 ≤ z then (blowupLaurent ℂ r).2.2.2.2.1.2.2 z.toNat k u else 0 := by
  classical
  have key : ∀ {degA : ℤ} (_ : degA < 0)
      {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
      (p : LaurentCompletionPresentation ℂ 2 degA K0 G),
      ∃ f : K0 →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ),
        ∀ u k (z : ℤ), ((f u).coeff k).coeff z =
          if 0 ≤ z then p.coefficient z.toNat k u else 0 := by
    intro degA hdegA K0 _ _ G p
    classical
    let data : LaurentGradedCompletionData ℂ 2 degA :=
      ⟨K0, inferInstance, inferInstance, G, p⟩
    have hsupp : ∀ u : K0,
        (∃ b : ℤ, ∀ k < b, ∀ z : ℕ, p.coefficient z k u = 0) ∧
        ∀ k : ℤ, {z : ℕ | p.coefficient z k u ≠ 0}.Finite :=
      fun u => laurentCoefficient_support degA hdegA data u
    let Q : K0 → ℤ → Polynomial ℂ := fun u k =>
      AddMonoidAlgebra.ofCoeff
        (Finsupp.onFinset (((hsupp u).2) k).toFinset
          (fun j : ℕ => p.coefficient j k u)
          (fun j hj => by
            rw [Set.Finite.mem_toFinset]
            exact hj))
    have hQ_coeff : ∀ (u : K0) (k : ℤ) (j : ℕ),
        (Q u k).coeff j = p.coefficient j k u := by
      intro u k j
      dsimp only [Q]
      rfl
    let P : K0 → ℤ → LaurentPolynomial ℂ :=
      fun u k => Polynomial.toLaurent (Q u k)
    have htoLaurent_coeff : ∀ (q : Polynomial ℂ) (z : ℤ),
        (Polynomial.toLaurent q).coeff z =
          if 0 ≤ z then q.coeff z.toNat else 0 := by
      intro q z
      by_cases hz : 0 ≤ z
      · have hz' : z = (z.toNat : ℤ) := by omega
        rw [ite_eq_left hz]
        conv_lhs => rw [hz']
        rw [LaurentPolynomial.coeff_toLaurent_natCast]
      · rw [ite_eq_right hz, LaurentPolynomial.coeff_toLaurent]
        exact Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff q) z (by
          rintro ⟨n, hn⟩
          have hn' : (n : ℤ) = z := by simpa using hn
          omega)
    have hP_coeff : ∀ (u : K0) (k : ℤ) (z : ℤ),
        (P u k).coeff z =
          if 0 ≤ z then p.coefficient z.toNat k u else 0 := by
      intro u k z
      dsimp only [P]
      rw [htoLaurent_coeff (Q u k) z]
      by_cases hz : 0 ≤ z
      · simp only [ite_eq_left hz]
        exact hQ_coeff u k z.toNat
      · simp only [ite_eq_right hz]
    have hP_zero_of : ∀ (u : K0) (b : ℤ),
        (∀ k < b, ∀ z : ℕ, p.coefficient z k u = 0) →
          ∀ k < b, P u k = 0 := by
      intro u b hb k hk
      have hQ0 : Q u k = 0 := by
        ext j
        rw [Polynomial.coeff_zero, hQ_coeff]
        exact hb k hk j
      dsimp only [P]
      rw [hQ0, map_zero]
    have hbdd : ∀ u : K0, ∃ b : ℤ, ∀ k < b, P u k = 0 := by
      intro u
      obtain ⟨b, hb⟩ := (hsupp u).1
      exact ⟨b, hP_zero_of u b hb⟩
    let fFun : K0 → LaurentSeries (LaurentPolynomial ℂ) := fun u =>
      HahnSeries.ofSuppBddBelow (fun k => P u k) (by
        obtain ⟨b, hb⟩ := hbdd u
        refine ⟨b, fun k hk => ?_⟩
        by_contra hbk
        exact hk (hb k (lt_of_not_ge hbk)))
    have hf_coeff : ∀ (u : K0) (k : ℤ) (z : ℤ),
        ((fFun u).coeff k).coeff z =
          if 0 ≤ z then p.coefficient z.toNat k u else 0 := by
      intro u k z
      simp only [fFun, HahnSeries.coeff_ofSuppBddBelow]
      exact hP_coeff u k z
    have fFun_ext : ∀ {s t : LaurentSeries (LaurentPolynomial ℂ)},
        (∀ k z, (s.coeff k).coeff z = (t.coeff k).coeff z) → s = t := by
      intro s t h
      apply HahnSeries.ext
      funext k
      apply LaurentPolynomial.ext
      intro z
      exact h k z
    have hP_mul_coeff : ∀ (a b : ℤ) (u v : K0) (z : ℤ),
        ((P u a) * (P v b)).coeff z =
          if 0 ≤ z then ∑ q ∈ Finset.HasAntidiagonal.antidiagonal z.toNat,
            p.coefficient q.1 a u * p.coefficient q.2 b v else 0 := by
      intro a b u v z
      have hmul : (P u a) * (P v b) = Polynomial.toLaurent (Q u a * Q v b) := by
        dsimp only [P]
        rw [map_mul]
      rw [hmul, htoLaurent_coeff (Q u a * Q v b) z]
      by_cases hz : 0 ≤ z
      · simp only [ite_eq_left hz]
        rw [Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hQ_coeff u a q.1, hQ_coeff v b q.2]
      · simp only [ite_eq_right hz]
    have hconst : ∀ (c : ℂ) (j : ℕ) (k : ℤ),
        p.coefficient j k (algebraMap ℂ K0 c) =
          if j = 0 ∧ k = 0 then c else 0 := by
      intro c j k
      have hpm : p.polynomialMap (LaurentPolynomial.C (Polynomial.C c)) =
          algebraMap ℂ K0 c := by
        have h1 : algebraMap ℂ (LaurentPolynomial (Polynomial ℂ)) c =
            LaurentPolynomial.C (Polynomial.C c) := by
          rw [LaurentPolynomial.algebraMap_apply, Polynomial.C_eq_algebraMap]
        rw [← h1]
        exact p.polynomialMap.commutes c
      rw [← hpm, coefficient_polynomialMap hdegA p]
      rw [LaurentPolynomial.C_apply]
      by_cases hk : k = 0
      · simp only [ite_eq_left hk]
        rw [Polynomial.coeff_C]
        by_cases hj : j = 0 <;> simp [hj, hk]
      · simp only [ite_eq_right hk]
        simp [hk]
    have hf_zero : fFun 0 = 0 := by
      apply fFun_ext
      intro k z
      rw [hf_coeff 0 k z, HahnSeries.coeff_zero]
      have h0 : ((0 : LaurentPolynomial ℂ).coeff z) = 0 := by simp
      rw [h0]
      by_cases hz : 0 ≤ z <;> simp [hz]
    have hf_add : ∀ x y : K0, fFun (x + y) = fFun x + fFun y := by
      intro x y
      apply fFun_ext
      intro k z
      rw [hf_coeff (x + y) k z, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hf_coeff x k z, hf_coeff y k z]
      by_cases hz : 0 ≤ z
      · simp only [ite_eq_left hz, map_add]
      · simp only [ite_eq_right hz, add_zero]
    have hf_const : ∀ c : ℂ, fFun (algebraMap ℂ K0 c) =
        HahnSeries.single 0 (LaurentPolynomial.C c) := by
      intro c
      apply fFun_ext
      intro k z
      rw [hf_coeff (algebraMap ℂ K0 c) k z, HahnSeries.coeff_single]
      by_cases hk : k = 0
      · simp only [ite_eq_left hk]
        rw [LaurentPolynomial.C_apply]
        by_cases hz : 0 ≤ z
        · simp only [ite_eq_left hz]
          rw [hconst c z.toNat k]
          by_cases hz0 : z = 0
          · subst hz0
            simp [hk]
          · have hzt : z.toNat ≠ 0 := by omega
            simp [hk, hz0, hzt]
        · simp only [ite_eq_right hz]
          have hz0 : z ≠ 0 := by omega
          simp [hz0]
      · simp only [ite_eq_right hk]
        by_cases hz : 0 ≤ z
        · simp only [ite_eq_left hz]
          rw [hconst c z.toNat k]
          simp [hk]
        · simp only [ite_eq_right hz]
          simp
    have hf_one : fFun 1 = 1 := by
      have h1 : (1 : K0) = algebraMap ℂ K0 1 := (map_one (algebraMap ℂ K0)).symm
      rw [h1, hf_const 1]
      rw [show LaurentPolynomial.C (1 : ℂ) = 1 from map_one LaurentPolynomial.C,
        HahnSeries.single_zero_one]
    have hf_commutes : ∀ c : ℂ, fFun (algebraMap ℂ K0 c) =
        algebraMap ℂ (LaurentSeries (LaurentPolynomial ℂ)) c := by
      intro c
      rw [hf_const c]
      have halg : algebraMap ℂ (HahnSeries ℤ (LaurentPolynomial ℂ)) c =
          HahnSeries.single 0 (LaurentPolynomial.C c) := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C, ← LaurentPolynomial.C_eq_algebraMap,
          HahnSeries.C_apply]
      exact halg.symm
    have hf_mul : ∀ x y : K0, fFun (x * y) = fFun x * fFun y := by
      intro x y
      obtain ⟨bx, hbx⟩ := (hsupp x).1
      obtain ⟨byy, hby⟩ := (hsupp y).1
      have hxord : (bx : WithTop ℤ) ≤ (fFun x).orderTop := by
        rw [HahnSeries.le_orderTop_iff_forall]
        intro j hj
        have hj' : j < bx := WithTop.coe_lt_coe.mp hj
        simpa only [fFun, HahnSeries.coeff_ofSuppBddBelow] using
          hP_zero_of x bx hbx j hj'
      have hyord : (byy : WithTop ℤ) ≤ (fFun y).orderTop := by
        rw [HahnSeries.le_orderTop_iff_forall]
        intro j hj
        have hj' : j < byy := WithTop.coe_lt_coe.mp hj
        simpa only [fFun, HahnSeries.coeff_ofSuppBddBelow] using
          hP_zero_of y byy hby j hj'
      apply fFun_ext
      intro k z
      by_cases hz : 0 ≤ z
      · rw [hf_coeff (x * y) k z]
        simp only [ite_eq_left hz]
        rw [LaurentSeries.coeff_mul_eq_sum hxord hyord k]
        have hsum_coeff : ((∑ i ∈ Finset.Icc bx (k - byy),
            (fFun x).coeff i * (fFun y).coeff (k - i) : LaurentPolynomial ℂ)).coeff z =
            ∑ i ∈ Finset.Icc bx (k - byy),
              ((fFun x).coeff i * (fFun y).coeff (k - i) : LaurentPolynomial ℂ).coeff z := by
          rw [AddMonoidAlgebra.coeff_sum]
          exact Finsupp.finsetSum_apply _ _ _
        rw [hsum_coeff]
        have hterm : ∀ i ∈ Finset.Icc bx (k - byy),
            ((fFun x).coeff i * (fFun y).coeff (k - i) : LaurentPolynomial ℂ).coeff z =
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal z.toNat,
                p.coefficient q.1 i x * p.coefficient q.2 (k - i) y := by
          intro i hi
          have hxi : (fFun x).coeff i = P x i := by
            simp only [fFun, HahnSeries.coeff_ofSuppBddBelow]
          have hyi : (fFun y).coeff (k - i) = P y (k - i) := by
            simp only [fFun, HahnSeries.coeff_ofSuppBddBelow]
          rw [hxi, hyi, hP_mul_coeff i (k - i) x y z]
          simp only [ite_eq_left hz]
        have hsub : Function.support (fun a : ℤ =>
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal z.toNat,
                p.coefficient q.1 a x * p.coefficient q.2 (k - a) y) ⊆
            ↑(Finset.Icc bx (k - byy)) := by
          intro a ha
          by_contra hnot
          apply ha
          apply Finset.sum_eq_zero
          intro q hq
          rcases lt_or_ge a bx with hlt | hge
          · rw [hbx a hlt q.1, zero_mul]
          · have hle_not : ¬ a ≤ k - byy := by
              intro hle
              exact hnot (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hge, hle⟩))
            have hlt : k - a < byy := by omega
            rw [hby (k - a) hlt q.2, mul_zero]
        have hmul_coef : p.coefficient z.toNat k (x * y) =
            ∑ᶠ a : ℤ, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal z.toNat,
              p.coefficient q.1 a x * p.coefficient q.2 (k - a) y := by
          have h := (laurentCoefficient_mul degA data x y z.toNat k).2
          simpa only [data] using h
        rw [hmul_coef]
        calc
          (∑ᶠ a : ℤ, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal z.toNat,
              p.coefficient q.1 a x * p.coefficient q.2 (k - a) y)
              = ∑ a ∈ Finset.Icc bx (k - byy),
                  ∑ q ∈ Finset.HasAntidiagonal.antidiagonal z.toNat,
                    p.coefficient q.1 a x * p.coefficient q.2 (k - a) y :=
                finsum_eq_sum_of_support_subset
                  (fun a : ℤ => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal z.toNat,
                    p.coefficient q.1 a x * p.coefficient q.2 (k - a) y) hsub
          _ = ∑ i ∈ Finset.Icc bx (k - byy),
                ((fFun x).coeff i * (fFun y).coeff (k - i) : LaurentPolynomial ℂ).coeff z := by
              refine Finset.sum_congr rfl fun i hi => ?_
              exact (hterm i hi).symm
      · rw [hf_coeff (x * y) k z]
        simp only [ite_eq_right hz]
        symm
        rw [LaurentSeries.coeff_mul_eq_sum hxord hyord k]
        have hsum_coeff : ((∑ i ∈ Finset.Icc bx (k - byy),
            (fFun x).coeff i * (fFun y).coeff (k - i) : LaurentPolynomial ℂ)).coeff z =
            ∑ i ∈ Finset.Icc bx (k - byy),
              ((fFun x).coeff i * (fFun y).coeff (k - i) : LaurentPolynomial ℂ).coeff z := by
          rw [AddMonoidAlgebra.coeff_sum]
          exact Finsupp.finsetSum_apply _ _ _
        rw [hsum_coeff]
        apply Finset.sum_eq_zero
        intro i hi
        have hxi : (fFun x).coeff i = P x i := by
          simp only [fFun, HahnSeries.coeff_ofSuppBddBelow]
        have hyi : (fFun y).coeff (k - i) = P y (k - i) := by
          simp only [fFun, HahnSeries.coeff_ofSuppBddBelow]
        rw [hxi, hyi, hP_mul_coeff i (k - i) x y z]
        simp only [ite_eq_right hz]
    refine ⟨{
      toFun := fFun
      map_one' := hf_one
      map_mul' := hf_mul
      map_zero' := hf_zero
      map_add' := hf_add
      commutes' := hf_commutes
    }, ?_⟩
    intro u k z
    exact hf_coeff u k z
  have hdegA : (if Even r then (-2 : ℤ) else -1) < 0 := by split_ifs <;> omega
  exact key hdegA (blowupLaurent ℂ r).presentation

end HodgeAtoms
