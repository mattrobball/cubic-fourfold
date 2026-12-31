module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A set of loop degrees closed under addition is preserved by inversion
when the inverse at the origin is already supported there. -/
theorem loopSupport_inverse
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (P : ℤ → Prop) (hPQR : ∀ a b, P a → P b → P (a + b))
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (A : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)))
    (hA : IsUnit A)
    (hApos : ∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), ¬ P z →
      ((((A i j).coeff d).coeff m).coeff k).coeff z = 0) :
    let origin (a : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
        𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let C : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) := A.map origin
    IsUnit C →
    (∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), ¬ P z →
      ((((Ring.inverse C i j).coeff d).coeff m).coeff k).coeff z = 0) →
    ∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), ¬ P z →
      ((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z = 0 := by
  classical
  intro origin C hC hCinv
  let B : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) := Ring.inverse A
  let M : Matrix K K 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) :=
    Ring.inverse C * (A - C)
  have hC0 : ∀ i j : K, ((C i j).coeff 0).coeff 0 = ((A i j).coeff 0).coeff 0 := by
    intro i j
    change ((origin (A i j)).coeff 0).coeff 0 = ((A i j).coeff 0).coeff 0
    dsimp [origin]
    rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hCm0 : ∀ (i j : K) (m : K →₀ ℕ), m ≠ 0 →
      ((C i j).coeff 0).coeff m = 0 := by
    intro i j m hm
    change ((origin (A i j)).coeff 0).coeff m = 0
    dsimp [origin]
    rw [TauCeti.NovikovSeries.coeff_single_same]
    exact TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm _
  have hCd0 : ∀ (i j : K) (d : D), d ≠ 0 → (C i j).coeff d = 0 := by
    intro i j d hd
    change (origin (A i j)).coeff d = 0
    dsimp [origin]
    exact TauCeti.NovikovSeries.coeff_single_of_ne hd _
  have hAC_origin : ∀ i j : K, (((A - C) i j).coeff 0).coeff 0 = 0 := by
    intro i j
    rw [Matrix.sub_apply, TauCeti.NovikovSeries.coeff_sub,
      TauCeti.SuperMvPowerSeries.coeff_sub, hC0 i j, sub_self]
  have hAC_pos : ∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), ¬ P z →
      (((((A - C) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hz
    by_cases hd : d = 0
    · subst hd
      by_cases hm : m = 0
      · subst hm
        rw [Matrix.sub_apply, TauCeti.NovikovSeries.coeff_sub,
          TauCeti.SuperMvPowerSeries.coeff_sub, hC0 i j, sub_self,
          HahnSeries.coeff_zero]
        simp [AddMonoidAlgebra.coeff_zero]
      · rw [Matrix.sub_apply, TauCeti.NovikovSeries.coeff_sub,
          TauCeti.SuperMvPowerSeries.coeff_sub, hCm0 i j m hm, sub_zero]
        exact hApos i j 0 m k z hz
    · rw [Matrix.sub_apply, TauCeti.NovikovSeries.coeff_sub,
        hCd0 i j d hd, sub_zero]
      exact hApos i j d m k z hz
  have hanti : Finset.HasAntidiagonal.antidiagonal (0 : K →₀ ℕ) = {(0, 0)} := by
    ext q
    simp [Prod.ext_iff]
  have hzero_mul : ∀ x y : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)),
      (((x * y).coeff 0).coeff 0) =
        ((x.coeff 0).coeff 0) * ((y.coeff 0).coeff 0) := by
    intro x y
    rw [novikovSuper_coeff_zero_mul hp x y,
      superCoeff_mul _ _ (oddSquarefree_zero p),
      hanti, Finset.sum_singleton]
    have hk0 : koszulExponent p 0 0 = 0 := by
      rw [TauCeti.koszulExponent_apply]
      simp
    rw [hk0, pow_zero, one_smul]
  have hM0 : ∀ i j : K, ((M i j).coeff 0).coeff 0 = 0 := by
    intro i j
    dsimp [M]
    rw [Matrix.mul_apply, TauCeti.NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hzero_mul (Ring.inverse C i l) ((A - C) l j), hAC_origin l j, mul_zero]
  have hMpos : ∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), ¬ P z →
      ((((M i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    exact loopSupport_matrix_mul (parity := p) (energy := e) hPQR
      (Ring.inverse C) (A - C) hCinv hAC_pos
  have hBeq : B = Ring.inverse C - M * B := by
    have hAB : A * B = 1 := by
      dsimp [B]
      exact Ring.mul_inverse_cancel A hA
    have hCMB : C * (M * B) = (A - C) * B := by
      dsimp [M]
      rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel C hC, one_mul]
    have hCX : C * (Ring.inverse C - M * B) = C * B := by
      rw [mul_sub, Ring.mul_inverse_cancel C hC, hCMB, sub_mul, hAB]
      abel
    have hXB : Ring.inverse C - M * B = B := by
      calc
        Ring.inverse C - M * B
            = Ring.inverse C * (C * (Ring.inverse C - M * B)) :=
              (Ring.inverse_mul_cancel_left C (Ring.inverse C - M * B) hC).symm
        _ = Ring.inverse C * (C * B) := by rw [hCX]
        _ = B := Ring.inverse_mul_cancel_left C B hC
    exact hXB.symm
  have hMB_zero : ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ) (i j : K), ¬ P z →
      (∀ (i2 j2 : K) (d2 : D) (m2 : K →₀ ℕ) (k2 z2 : ℤ), ¬ P z2 →
        (e d2 < e d ∨ (d2 = d ∧ (Finsupp.degree m2 : ℕ) < (Finsupp.degree m : ℕ))) →
        ((((B i2 j2).coeff d2).coeff m2).coeff k2).coeff z2 = 0) →
      (((((M * B) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro d m k z i j hz hBsmall
    rw [Matrix.mul_apply]
    refine Finset.sum_induction _ (fun s : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) =>
      (((s.coeff d).coeff m).coeff k).coeff z = 0) ?_ ?_ ?_
    · intro s t hs ht
      rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
        HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs, ht, add_zero]
    · rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero]
      rfl
    · intro l _
      rw [TauCeti.NovikovSeries.coeff_mul]
      refine Finset.sum_induction _ (fun s : TauCeti.SuperMvPowerSeries p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))) =>
        ((s.coeff m).coeff k).coeff z = 0) ?_ ?_ ?_
      · intro s t hs ht
        rw [TauCeti.SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs, ht, add_zero]
      · rw [TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
          AddMonoidAlgebra.coeff_zero]
        rfl
      · intro q hq
        have hqsum : q.1 + q.2 = d := ((Set.Finite.mem_toFinset _).mp hq).1
        have hterm_zero : ∀ r, r ∈ Finset.HasAntidiagonal.antidiagonal m →
            ((((M i l).coeff q.1).coeff r.1 * (((B l j).coeff q.2).coeff r.2)).coeff k).coeff z = 0 := by
          intro r hr
          have hrsum : r.1 + r.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
          have hMzero_or_small :
              (((M i l).coeff q.1).coeff r.1 = 0) ∨
              (e q.2 < e d ∨ (q.2 = d ∧
                (Finsupp.degree r.2 : ℕ) < (Finsupp.degree m : ℕ))) := by
            by_cases hq1 : q.1 = 0
            · by_cases hr1 : r.1 = 0
              · left
                rw [hq1, hr1, hM0 i l]
              · refine Or.inr (Or.inr ?_)
                have hq2 : q.2 = d := by
                  rw [← hqsum, hq1, zero_add]
                refine ⟨hq2, ?_⟩
                have hdeg1 : (Finsupp.degree r.1 : ℕ) ≠ 0 := by
                  intro h0
                  exact hr1 ((Finsupp.degree_eq_zero_iff r.1).mp h0)
                have hdegm : (Finsupp.degree m : ℕ) =
                    (Finsupp.degree r.1 : ℕ) + (Finsupp.degree r.2 : ℕ) := by
                  calc
                    (Finsupp.degree m : ℕ) = (Finsupp.degree (r.1 + r.2) : ℕ) := by rw [hrsum]
                    _ = (Finsupp.degree r.1 : ℕ) + (Finsupp.degree r.2 : ℕ) := by rw [map_add]
                omega
            · refine Or.inr (Or.inl ?_)
              have hpos1 : 0 < e q.1 := hp q.1 hq1
              have heq : e d = e q.1 + e q.2 := by
                rw [← hqsum, map_add]
              linarith
          rcases hMzero_or_small with hMzero | hsmall
          · rw [hMzero, zero_mul, HahnSeries.coeff_zero]
            simp [AddMonoidAlgebra.coeff_zero]
          · rw [HahnSeries.coeff_mul]
            refine Finset.sum_induction _ (fun s : LaurentPolynomial ℂ => s.coeff z = 0) ?_ ?_ ?_
            · intro s t hs ht
              rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs, ht, add_zero]
            · rw [AddMonoidAlgebra.coeff_zero]
              rfl
            · intro ij _
              rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
              refine Finset.sum_eq_zero fun h _ => ?_
              by_cases hneg : ¬ P h
              · rw [hMpos i l q.1 r.1 ij.1 h hneg, zero_mul]
              · have hz2 : ¬ P (-h + z) := by
                  intro hright
                  apply hz
                  simpa only [add_neg_cancel_left] using hPQR h (-h + z) (not_not.mp hneg) hright
                rw [hBsmall l j q.2 r.2 ij.2 (-h + z) hz2 hsmall, mul_zero]
        by_cases hm : OddSquarefree p m
        · rw [superCoeff_mul _ _ hm]
          refine Finset.sum_induction _ (fun s : LaurentSeries (LaurentPolynomial ℂ) =>
            ((s.coeff k).coeff z = 0)) ?_ ?_ ?_
          · intro s t hs ht
            rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs, ht, add_zero]
          · rw [HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero]
            rfl
          · intro r hr
            rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) with hu | hu
            · rw [hu, one_smul]
              exact hterm_zero r hr
            · rw [hu, Units.neg_smul, one_smul, HahnSeries.coeff_neg,
                AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hterm_zero r hr, neg_zero]
        · rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
            HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero]
          rfl
  let μ : D → ℕ := fun d => Nat.card {x : D | e x < e d}
  have hμ_lt : ∀ {d d' : D}, e d' < e d → μ d' < μ d := by
    intro d d' hlt
    unfold μ
    refine Set.Finite.card_lt_card (hfin (e d)) ?_
    refine Set.ssubset_iff_exists.mpr ⟨?_, ?_⟩
    · intro x hx
      exact lt_trans hx hlt
    · refine ⟨d', hlt, ?_⟩
      exact lt_irrefl (e d')
  have houter : ∀ n : ℕ, ∀ d : D, μ d = n →
      ∀ (m : K →₀ ℕ) (k z : ℤ) (i j : K), ¬ P z →
        ((((B i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hd
      have hinner : ∀ q : ℕ, ∀ (m : K →₀ ℕ),
          (Finsupp.degree m : ℕ) = q →
          ∀ (k z : ℤ) (i j : K), ¬ P z →
            ((((B i j).coeff d).coeff m).coeff k).coeff z = 0 := by
        intro q
        induction q using Nat.strong_induction_on with
        | ind q ihq =>
          intro m hm k z i j hz
          have hBsmall : ∀ (i2 j2 : K) (d2 : D) (m2 : K →₀ ℕ) (k2 z2 : ℤ), ¬ P z2 →
              (e d2 < e d ∨ (d2 = d ∧ (Finsupp.degree m2 : ℕ) < (Finsupp.degree m : ℕ))) →
              ((((B i2 j2).coeff d2).coeff m2).coeff k2).coeff z2 = 0 := by
            intro i2 j2 d2 m2 k2 z2 hz2 hsmall
            rcases hsmall with hlt | ⟨hd2, hdeg⟩
            · have hcard : μ d2 < n := by
                rw [← hd]
                exact hμ_lt hlt
              exact ih (μ d2) hcard d2 rfl m2 k2 z2 i2 j2 hz2
            · subst hd2
              have hdeg' : (Finsupp.degree m2 : ℕ) < q := by
                rw [hm] at hdeg
                exact hdeg
              exact ihq (Finsupp.degree m2 : ℕ) hdeg' m2 rfl k2 z2 i2 j2 hz2
          have hMBz := hMB_zero d m k z i j hz hBsmall
          have hBeqij : B i j = Ring.inverse C i j - (M * B) i j := by
            simpa only [Matrix.sub_apply] using congrFun (congrFun hBeq i) j
          rw [hBeqij, TauCeti.NovikovSeries.coeff_sub,
            TauCeti.SuperMvPowerSeries.coeff_sub, HahnSeries.coeff_sub,
            AddMonoidAlgebra.coeff_sub_apply, hCinv i j d m k z hz,
            zero_sub, neg_eq_zero]
          exact hMBz
      intro m k z i j hz
      exact hinner (Finsupp.degree m : ℕ) m rfl k z i j hz
  have hBpos : ∀ i j (d : D) (m : K →₀ ℕ) (k z : ℤ), ¬ P z →
      ((((B i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hz
    exact houter (μ d) d rfl m k z i j hz
  exact hBpos

end HodgeAtoms
