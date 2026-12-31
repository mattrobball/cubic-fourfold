module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_operator_gaussian
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_operator_gaussian
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

public section

open scoped LaurentPolynomial

namespace HodgeAtoms

/-- The constant term of the negative QRR exponent is zero, and its coefficient map is the
negative-weight Laurent-polynomial expansion in the two weight channels. -/
theorem qrrNegExpSeries_coeff_laurent
    {H : Type*} [Ring H] [Algebra ℂ H]
    {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra ℂ R] [IsScalarTower ℚ ℂ R]
    (i : R →ₐ[ℂ] H[T;T⁻¹]) (z : Rˣ)
    (hz : i (z : R) = LaurentPolynomial.T 1)
    (r : ℕ) (ch : Fin r → R) (c : ({-1, 1} : Finset ℤ) → ℕ → H)
    (hchern : ∀ l : ℕ, i (MvPolynomial.aeval ch
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R))) =
      LaurentPolynomial.C (c ⟨-1, by decide⟩ l))
    (c_one : ∀ l : ℕ, c ⟨1, by decide⟩ l = if l = 0 then 1 else 0) :
    PowerSeries.constantCoeff (qrrNegExpSeries r R ch z) = 0 ∧
    ∀ e : ℕ, i (PowerSeries.coeff e (qrrNegExpSeries r R ch z)) =
      ∑ v : ({-1, 1} : Finset ℤ),
        ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e + 1),
          QRR.qrrCoefficient (v : ℤ) e lm.2 •
            (LaurentPolynomial.C (-c v lm.1) *
              LaurentPolynomial.T ((lm.2 : ℤ) - 1)) := by
  classical
  have hzero : PowerSeries.constantCoeff (qrrNegExpSeries r R ch z) = 0 := by
    rw [qrrNegExpSeries, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp
  refine ⟨hzero, ?_⟩
  intro e
  by_cases he : e = 0
  · subst e
    rw [qrrNegExpSeries, PowerSeries.coeff_mk]
    simp [QRR.qrrCoefficient, QRR.twistParameter]
  · rw [qrrNegExpSeries, PowerSeries.coeff_mk, ite_eq_right he]
    let cOf : Option Unit → ℕ → H := fun α l =>
      Option.elim α (if l = 0 then (1 : H) else 0)
        (fun _ => c ⟨-1, by decide⟩ l)
    let F : Option Unit → H[T;T⁻¹] := fun α =>
      ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e + 1),
        QRR.qrrCoefficient (qrrWeight α) e lm.2 •
          (LaurentPolynomial.C (cOf α lm.1) *
            LaurentPolynomial.T ((lm.2 : ℤ) - 1))
    let G : ({-1, 1} : Finset ℤ) → H[T;T⁻¹] := fun v =>
      ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e + 1),
        QRR.qrrCoefficient (v : ℤ) e lm.2 •
          (LaurentPolynomial.C (c v lm.1) *
            LaurentPolynomial.T ((lm.2 : ℤ) - 1))
    have hzpow : ∀ n : ℤ, i (((z ^ n : Rˣ)) : R) = LaurentPolynomial.T n := by
      intro n
      let f : Rˣ →* (H[T;T⁻¹])ˣ := Units.map i.toRingHom.toMonoidHom
      have hf : f z = LaurentPolynomial.genericUnit H := by
        apply Units.ext
        rw [LaurentPolynomial.genericUnit_val]
        exact hz
      have hpow : f (z ^ n) = (LaurentPolynomial.genericUnit H) ^ n := by
        rw [map_zpow f z n, hf]
      have hcoeeq :
          ((f (z ^ n) : (H[T;T⁻¹])ˣ) : H[T;T⁻¹]) = i (((z ^ n : Rˣ)) : R) := rfl
      rw [← hcoeeq, hpow, LaurentPolynomial.genericUnit_zpow_val]
    have hq : ∀ (a : ℤ) (m : ℕ),
        i (algebraMap ℚ R (qrrCoeffRat a e m)) =
          algebraMap ℂ (H[T;T⁻¹]) (QRR.qrrCoefficient a e m) := by
      intro a m
      calc
        i (algebraMap ℚ R (qrrCoeffRat a e m))
            = i (algebraMap ℂ R (algebraMap ℚ ℂ (qrrCoeffRat a e m))) := by
                rw [IsScalarTower.algebraMap_apply ℚ ℂ R (qrrCoeffRat a e m)]
        _ = algebraMap ℂ (H[T;T⁻¹]) (algebraMap ℚ ℂ (qrrCoeffRat a e m)) := by
                exact AlgHom.commutes i _
        _ = algebraMap ℂ (H[T;T⁻¹]) (QRR.qrrCoefficient a e m) := by
                rw [qrrCoefficient_eq_rat a e m]
    have hcval : ∀ (α : Option Unit) (l : ℕ),
        i (Option.elim α (if l = 0 then (1 : R) else 0)
            (fun _ => MvPolynomial.aeval ch
              ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R)))) =
          LaurentPolynomial.C (cOf α l) := by
      intro α l
      cases α with
      | none =>
          rw [Option.elim_none]
          by_cases hl : l = 0
          · rw [hl]
            simp [cOf]
          · simp [cOf, hl]
      | some u =>
          cases u
          simpa [cOf, Option.elim_some] using hchern l
    have hmap :
        i (- ∑ α : Option Unit,
              ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e + 1),
                algebraMap ℚ R (qrrCoeffRat (qrrWeight α) e lm.2) *
                  (Option.elim α (if lm.1 = 0 then (1 : R) else 0)
                    (fun _ => MvPolynomial.aeval ch
                      ((TauCeti.chernCharacterPolynomial r lm.1).map (algebraMap ℚ R)))) *
                  (((z ^ ((lm.2 : ℤ) - 1) : Rˣ)) : R))
          = - ∑ α : Option Unit, F α := by
      rw [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum]
      dsimp only [F]
      refine Finset.sum_congr rfl fun lm _ => ?_
      rw [map_mul, map_mul, hq, hcval, hzpow, Algebra.smul_def, mul_assoc]
    have hRHSneg :
        (∑ v : ({-1, 1} : Finset ℤ),
          ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e + 1),
            QRR.qrrCoefficient (v : ℤ) e lm.2 •
              (LaurentPolynomial.C (-c v lm.1) *
                LaurentPolynomial.T ((lm.2 : ℤ) - 1)))
          = - ∑ v : ({-1, 1} : Finset ℤ), G v := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [G]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun lm _ => ?_
      rw [map_neg, neg_mul, smul_neg]
    have hFnone : F none = G ⟨1, by decide⟩ := by
      dsimp only [F, G]
      refine Finset.sum_congr rfl fun lm _ => ?_
      simp [cOf, qrrWeight, c_one lm.1]
    have hFsome : F (some ()) = G ⟨-1, by decide⟩ := by
      dsimp only [F, G]
      refine Finset.sum_congr rfl fun lm _ => ?_
      simp [cOf, qrrWeight]
    have hOption : (∑ α : Option Unit, F α) = F none + F (some ()) := by
      rw [Fintype.sum_option]
      simp
    have hGpair : (∑ v : ({-1, 1} : Finset ℤ), G v)
        = G ⟨-1, by decide⟩ + G ⟨1, by decide⟩ := by
      let e : Option Unit ≃ ({-1, 1} : Finset ℤ) :=
      { toFun := fun o =>
          match o with
          | none => ⟨1, by decide⟩
          | some _ => ⟨-1, by decide⟩
        invFun := fun v => if (v : ℤ) = 1 then none else some ()
        left_inv := by
          intro o
          cases o with
          | none => simp
          | some u => cases u; simp
        right_inv := by
          intro v
          have hv : (v : ℤ) = -1 ∨ (v : ℤ) = 1 := by
            rcases Finset.mem_insert.mp v.2 with h | h
            · exact Or.inl h
            · exact Or.inr (Finset.mem_singleton.mp h)
          rcases hv with h | h
          · apply Subtype.ext
            simp [h]
          · apply Subtype.ext
            simp [h] }
      have hsum_e : (∑ v : ({-1, 1} : Finset ℤ), G v)
          = ∑ o : Option Unit, G (e o) :=
        (Fintype.sum_equiv e (fun o => G (e o)) G (fun _ => rfl)).symm
      rw [hsum_e, Fintype.sum_option]
      simp [e]
      rw [add_comm]
    have hS : (∑ α : Option Unit, F α) = ∑ v : ({-1, 1} : Finset ℤ), G v := by
      rw [hOption, hFnone, hFsome, hGpair, add_comm]
    rw [hmap, hRHSneg]
    exact congrArg (fun x : H[T;T⁻¹] => -x) hS

end HodgeAtoms
