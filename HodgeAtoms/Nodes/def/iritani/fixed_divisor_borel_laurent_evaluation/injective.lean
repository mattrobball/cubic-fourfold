module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- On a fixed component, evaluating ordinary Laurent coefficients at `λ` loses nothing. -/
theorem fixedDivisorBorelLaurentEvaluation_eval₂_injective (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ Q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      Q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) = 0 → Q = 0 := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro Q hQ
  let D := Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
  have hD : D ≤ nonZeroDivisors (MvPolynomial Bool ℂ) :=
    Submonoid.closure_le.mpr fun s hs => mem_nonZeroDivisors_of_ne_zero hs.1
  have hinj : Function.Injective
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)) :=
    IsLocalization.injective (HomogeneousParameterLocalization ℂ) hD
  let lam : HomogeneousParameterLocalization ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (X true)
  let u : (HomogeneousParameterLocalization ℂ)ˣ :=
    (IsLocalization.map_units (S := HomogeneousParameterLocalization ℂ)
      (⟨X false, Submonoid.subset_closure ⟨X_ne_zero false, 1, isHomogeneous_X ℂ false⟩⟩ :
        D)).unit
  have hu : (u : HomogeneousParameterLocalization ℂ) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (X false) :=
    IsUnit.unit_spec _
  let v : ℕ × ℤ → HomogeneousParameterLocalization ℂ := fun i =>
    lam ^ i.1 * ((u ^ i.2 : (HomogeneousParameterLocalization ℂ)ˣ) :
      HomogeneousParameterLocalization ℂ)
  have hv : LinearIndependent ℂ v := by
    classical
    rw [linearIndependent_iff']
    intro s g hg i hi
    let N : ℕ := s.sup fun j => j.2.natAbs
    have hN : ∀ j ∈ s, (((j.2 + N).toNat : ℕ) : ℤ) = j.2 + N := by
      intro j hj
      have h : j.2.natAbs ≤ N := Finset.le_sup (f := fun j : ℕ × ℤ => j.2.natAbs) hj
      omega
    let e : ℕ × ℤ → (Bool →₀ ℕ) := fun j =>
      Finsupp.single true j.1 + Finsupp.single false (j.2 + N).toNat
    let P : MvPolynomial Bool ℂ := ∑ j ∈ s, monomial (e j) (g j)
    have hterm : ∀ j ∈ s,
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (monomial (e j) (g j)) =
          (g j • v j) * (u : HomogeneousParameterLocalization ℂ) ^ N := by
      intro j hj
      have hm : monomial (e j) (g j) =
          C (g j) * X true ^ j.1 * X false ^ (j.2 + N).toNat := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
      have hz : u ^ j.2 * u ^ N = u ^ (j.2 + N).toNat := by
        rw [← zpow_natCast u N, ← zpow_add, ← zpow_natCast u (j.2 + N).toNat, hN j hj]
      have hz' := congrArg (fun w : (HomogeneousParameterLocalization ℂ)ˣ =>
        (w : HomogeneousParameterLocalization ℂ)) hz
      simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hz'
      rw [hm, map_mul, map_mul, map_pow, map_pow, ← hu, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, Algebra.smul_def, ← hz']
      simp only [v, lam, mul_assoc]
    have hP : P = 0 := by
      apply hinj
      rw [map_zero, map_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, hg, zero_mul]
    have hcoeff := congrArg (MvPolynomial.lcoeff ℂ (e i)) hP
    rw [map_zero, map_sum, Finset.sum_eq_single i] at hcoeff
    · simpa only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, if_true] using hcoeff
    · intro j hj hji
      rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, if_neg]
      intro h
      apply hji
      have h1 := DFunLike.congr_fun h true
      have h2 := DFunLike.congr_fun h false
      simp only [e, Finsupp.add_apply, Finsupp.single_apply, reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, add_zero, zero_add] at h1 h2
      refine Prod.ext h1 ?_
      have a := hN j hj
      have b := hN i hi
      omega
    · exact fun h => (h hi).elim
  let G : (ℕ × ℤ →₀ OrdinaryCohomologyRing F ℂ) →+
      Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    Finsupp.liftAddHom fun i => (Polynomial.monomial i.1).toAddMonoidHom.comp
      ((AddMonoidHom.mulRight (LaurentPolynomial.T i.2)).comp
        (LaurentPolynomial.C : OrdinaryCohomologyRing F ℂ →+* _).toAddMonoidHom)
  have hG : ∀ (i : ℕ × ℤ) (h : OrdinaryCohomologyRing F ℂ),
      G (Finsupp.single i h) =
        Polynomial.monomial i.1 (LaurentPolynomial.C h * LaurentPolynomial.T i.2) := by
    intro i h
    simp [G]
  have hsurj : ∀ R : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      ∃ c, G c = R := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨c, rfl⟩ := hp
      obtain ⟨d, rfl⟩ := hq
      exact ⟨c + d, map_add _ _ _⟩
    | monomial n b =>
      induction b using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨c, hc⟩ := hp
        obtain ⟨d, hd⟩ := hq
        exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩
      | C_mul_T m a => exact ⟨Finsupp.single (n, m) a, hG (n, m) a⟩
  let E := trivialActionLocalizedEquiv F (fun _ _ => rfl)
  let L := Finsupp.linearCombination ℂ v
  have htmul : ∀ (s : HomogeneousParameterLocalization ℂ) (h : OrdinaryCohomologyRing F ℂ),
      E (s ⊗ₜ[ℂ] h) = algebraMap (HomogeneousParameterLocalization ℂ)
        (LocalizedBorelLoopCohomology F ℂ) s * embedOrdinaryToLocalized F h := by
    intro s h
    have h1 : E ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℂ] h) =
        embedOrdinaryToLocalized F h := by
      rw [embedOrdinaryToLocalized_spec.1 F h]
      exact (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.1 _
    have h2 : s ⊗ₜ[ℂ] h = algebraMap (HomogeneousParameterLocalization ℂ)
        (HomogeneousParameterLocalization ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) s *
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℂ] h) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.algebraMap_self_apply, mul_one, one_mul]
    rw [h2, map_mul, AlgEquiv.commutes, h1]
  have hlam : localizedLambda F = algebraMap (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ) lam := by
    rw [localizedLambda_def]
    exact IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) (X true)
  have hev : ∀ c : ℕ × ℤ →₀ OrdinaryCohomologyRing F ℂ,
      (G c).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        E (L.rTensor (OrdinaryCohomologyRing F ℂ)
          ((TensorProduct.finsuppScalarLeft ℂ (OrdinaryCohomologyRing F ℂ) (ℕ × ℤ)).symm c)) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, Polynomial.eval₂_add, hc, hd]
    | single i h =>
      rw [hG, Polynomial.eval₂_monomial, TensorProduct.finsuppScalarLeft_symm_apply_single,
        LinearMap.rTensor_tmul]
      have hL : L (Finsupp.single i 1) = v i := by simp [L]
      rw [hL, htmul, map_mul,
        (fixedDivisorBorelLaurentEvaluation_spec F).1,
        (fixedDivisorBorelLaurentEvaluation_spec F).2.1, hlam]
      simp only [v]
      rw [mul_assoc, ← map_pow (algebraMap (HomogeneousParameterLocalization ℂ)
          (LocalizedBorelLoopCohomology F ℂ)), ← map_mul, mul_comm (lam ^ i.1)]
      exact (Algebra.commutes _ _).symm
  obtain ⟨c, rfl⟩ := hsurj Q
  rw [hev] at hQ
  have hrT : Function.Injective (L.rTensor (OrdinaryCohomologyRing F ℂ)) :=
    Module.Flat.rTensor_preserves_injective_linearMap L hv
  have h0 : L.rTensor (OrdinaryCohomologyRing F ℂ)
      ((TensorProduct.finsuppScalarLeft ℂ (OrdinaryCohomologyRing F ℂ) (ℕ × ℤ)).symm c) = 0 :=
    E.injective (hQ.trans (map_zero E).symm)
  have h1 := hrT (h0.trans (map_zero _).symm)
  rw [LinearEquiv.map_eq_zero_iff] at h1
  rw [h1, map_zero]

end HodgeAtoms
