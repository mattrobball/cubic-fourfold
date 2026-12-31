module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists_general

public section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- Evaluation at the localized parameter `λ` of the central polynomial obtained
from a polynomial in `λ` and `z` by sending `λ` to the polynomial variable and
`z` to the central monomial `T 1` is the algebra map from `ℂ[λ, z]`. -/
theorem polynomial_map_aeval_eval₂_eq_algebraMap (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ d : MvPolynomial Bool ℂ,
      ((MvPolynomial.aeval (fun b => cond b Polynomial.X (Polynomial.C
          (⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
            (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩ :
            Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))))) d).map
        (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) d := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  set zc : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
      (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩ with hzc
  set θ : MvPolynomial Bool ℂ →ₐ[ℂ]
      Polynomial (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
    MvPolynomial.aeval (fun b => cond b Polynomial.X (Polynomial.C zc)) with hθ
  intro d
  have hevC : ∀ a : ℂ,
      fixedDivisorBorelLaurentEvaluation F
          (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a) =
        algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) a := by
    intro a
    rw [LaurentPolynomial.algebraMap_apply,
      (fixedDivisorBorelLaurentEvaluation_spec F).1]
    exact (embedOrdinaryToLocalized F).commutes a
  have halgC : ∀ a : ℂ,
      algebraMap ℂ (Polynomial (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))) a =
        Polynomial.C (algebraMap ℂ (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) a) := by
    intro a
    simpa using ((Polynomial.CAlgHom ℂ (Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))).commutes a).symm
  have hmul : ∀ q₁ q₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (q₁ * q₂).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        q₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          q₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
    intro q₁ q₂
    have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
      intro a
      rw [localizedLambda_def]
      exact (Algebra.commutes (MvPolynomial.X true) (fixedDivisorBorelLaurentEvaluation F a)).symm
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf (q₁ * q₂),
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₁,
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₂, map_mul]
  have hX : ∀ b : Bool,
      ((θ (MvPolynomial.X b)).map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (MvPolynomial.X b) := by
    intro b
    cases b with
    | false =>
      have hθf : θ (MvPolynomial.X false) = Polynomial.C zc := by simp [hθ]
      rw [hθf, Polynomial.map_C, Polynomial.eval₂_C]
      have hval : (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom zc =
          LaurentPolynomial.T 1 := rfl
      rw [hval]
      have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
      simpa using h
    | true =>
      have hθt : θ (MvPolynomial.X true) = Polynomial.X := by simp [hθ]
      rw [hθt, Polynomial.map_X, Polynomial.eval₂_X, localizedLambda_def]
  induction d using MvPolynomial.induction_on with
  | C a =>
    have hθC : θ (MvPolynomial.C a) =
        Polynomial.C (algebraMap ℂ (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) a) := by
      rw [hθ, MvPolynomial.aeval_C, halgC a]
    rw [hθC, Polynomial.map_C, Polynomial.eval₂_C]
    have hval : (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom
          (algebraMap ℂ (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) a) =
        algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) a :=
      (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.commutes a
    rw [hval, hevC a]
    rw [← MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ)
        (LocalizedBorelLoopCohomology F ℂ) a]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.map_add, Polynomial.eval₂_add, ihp, ihq, map_add]
  | mul_X p b ih =>
    rw [map_mul, Polynomial.map_mul, hmul, ih, hX b, map_mul]

/-- A nonzero homogeneous polynomial in `λ` and `z`, sent to the central
polynomial ring by sending `λ` to the polynomial variable and `z` to the
central monomial `T 1`, has unit leading coefficient: its leading coefficient
is a nonzero complex scalar times a power of `T 1`. -/
theorem isUnit_leadingCoeff_aeval_of_isHomogeneous_ne_zero (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ {d : MvPolynomial Bool ℂ} {n : ℕ}, d ≠ 0 → d.IsHomogeneous n →
      IsUnit ((MvPolynomial.aeval (fun b => cond b Polynomial.X (Polynomial.C
          (⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
            (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩ :
            Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))))) d).leadingCoeff) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  set zc : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
      (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩ with hzc
  set θ : MvPolynomial Bool ℂ →ₐ[ℂ]
      Polynomial (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
    MvPolynomial.aeval (fun b => cond b Polynomial.X (Polynomial.C zc)) with hθ
  intro d n hd0 hhom
  have halgC : ∀ a : ℂ,
      algebraMap ℂ (Polynomial (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))) a =
        Polynomial.C (algebraMap ℂ (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) a) := by
    intro a
    simpa using ((Polynomial.CAlgHom ℂ (Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))).commutes a).symm
  have hzunit : IsUnit zc := by
    set zinv : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
      ⟨LaurentPolynomial.T (-1), Subalgebra.mem_center_iff.mpr
        (fun b1 => (LaurentPolynomial.commute_T (-1) b1).symm.eq)⟩ with hzinv
    have h1 : zc * zinv = 1 := by
      apply Subtype.ext
      show LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) =
        (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      rw [← LaurentPolynomial.T_add, show (1 : ℤ) + (-1) = 0 by norm_num,
        LaurentPolynomial.T_zero]
    have h2 : zinv * zc = 1 := by
      apply Subtype.ext
      show LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 =
        (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by norm_num,
        LaurentPolynomial.T_zero]
    exact ⟨⟨zc, zinv, h1, h2⟩, rfl⟩
  have hsum : ∀ m ∈ d.support, m true + m false = n := by
    intro m hm
    have hdeg : m.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hhom (MvPolynomial.mem_support_iff.mp hm)
    have hdegsum : m.degree = m true + m false := by
      show m.sum (fun _ e => e) = m true + m false
      rw [Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_bool]
    rw [hdegsum] at hdeg
    exact hdeg
  have hsupp : d.support.Nonempty := by
    by_contra hempty
    apply hd0
    rw [MvPolynomial.eq_zero_iff]
    intro m
    by_contra hc
    have hmem : m ∈ d.support := MvPolynomial.mem_support_iff.mpr hc
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hmem
    simp at hmem
  set i0 := (d.support.image (fun m => m true)).max'
    (hsupp.image _) with hi0
  obtain ⟨m0, hm0, hm0eq⟩ : ∃ m ∈ d.support, m true = i0 := by
    have hmem : i0 ∈ d.support.image (fun m => m true) :=
      Finset.max'_mem _ _
    exact Finset.mem_image.mp hmem
  have hmax : ∀ m ∈ d.support, m true ≤ i0 := by
    intro m hm
    exact Finset.le_max' (d.support.image (fun m => m true)) (m true)
      (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  have hcoeff_sum_poly : ∀ (t : Finset (Bool →₀ ℕ))
      (g : (Bool →₀ ℕ) → Polynomial (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))) (i : ℕ),
      (∑ k ∈ t, g k).coeff i = ∑ k ∈ t, (g k).coeff i := by
    intro t g i
    classical
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hprod_eq : ∀ m : Bool →₀ ℕ,
      m.prod (fun i k => (cond i Polynomial.X (Polynomial.C zc)) ^ k) =
        Polynomial.X ^ (m true) * (Polynomial.C zc) ^ (m false) := by
    intro m
    rw [Finsupp.prod_fintype _ _ (fun i => by simp), Fintype.prod_bool]
    rfl
  have hterm_eq : ∀ m : Bool →₀ ℕ,
      θ (MvPolynomial.monomial m (d.coeff m)) =
        Polynomial.monomial (m true)
          (algebraMap ℂ (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (d.coeff m) * zc ^ (m false)) := by
    intro m
    rw [hθ, MvPolynomial.aeval_monomial, hprod_eq m, halgC (d.coeff m),
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_pow, Polynomial.C_mul]
    ring
  have hθcoeff : ∀ i : ℕ, (θ d).coeff i =
      ∑ m ∈ d.support, (if m true = i then
          algebraMap ℂ (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (d.coeff m) *
            zc ^ (m false) else 0) := by
    intro i
    conv_lhs => rw [MvPolynomial.as_sum d]
    rw [map_sum, hcoeff_sum_poly]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hterm_eq m]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hc0ne : d.coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have hcoeff_i0 : (θ d).coeff i0 =
      algebraMap ℂ (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (d.coeff m0) *
        zc ^ (n - i0) := by
    rw [hθcoeff i0, Finset.sum_eq_single m0]
    · rw [if_pos hm0eq]
      have hfalse : m0 false = n - i0 := by
        have h := hsum m0 hm0
        omega
      rw [hfalse]
    · intro m hm hne
      rw [if_neg]
      intro hmi
      apply hne
      have h1 := hsum m hm
      have h2 := hsum m0 hm0
      ext b
      cases b with
      | false => omega
      | true => omega
    · intro hnot
      exact absurd hm0 hnot
  have hcoeff_gt : ∀ i : ℕ, i0 < i → (θ d).coeff i = 0 := by
    intro i hi
    rw [hθcoeff i]
    apply Finset.sum_eq_zero
    intro m hm
    rw [if_neg]
    intro hmi
    have hle := hmax m hm
    omega
  have hunit_scalar : IsUnit (algebraMap ℂ (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (d.coeff m0)) :=
    (isUnit_iff_ne_zero.mpr hc0ne).map
      (algebraMap ℂ (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))))
  have hunit_coeff : IsUnit ((θ d).coeff i0) := by
    rw [hcoeff_i0]
    exact hunit_scalar.mul (hzunit.pow _)
  by_cases h01 : (0 : Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) = 1
  · have hkey : ∀ x : Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)), x = 0 := by
      intro x
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [← h01]
        _ = 0 := mul_zero x
    haveI : Subsingleton (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
      ⟨fun a b => by rw [hkey a, hkey b]⟩
    exact ⟨1, Subsingleton.elim _ _⟩
  · haveI : Nontrivial (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
      ⟨⟨1, 0, fun h => h01 h.symm⟩⟩
    have hdeg : (θ d).natDegree = i0 :=
      le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => hcoeff_gt i hi))
        (Polynomial.le_natDegree_of_ne_zero hunit_coeff.ne_zero)
    show IsUnit (θ d).leadingCoeff
    rw [show (θ d).leadingCoeff = (θ d).coeff (θ d).natDegree from rfl, hdeg]
    exact hunit_coeff

/-- A class whose product with the value of a central denominator with unit
leading coefficient is the value of a numerator polynomial has an expansion at
`1 / λ = 0`. -/
theorem centerInverseLambdaExpansion_exists_of_denominator (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ)
      (s : Polynomial (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))))
      (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      IsUnit s.leadingCoeff →
      IsUnit ((s.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) →
      (s.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * x =
        p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) →
      ∃ e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F x e := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x s p hslead hsunit hval
  obtain ⟨e, he⟩ := exists_laurentSeries_coeff_sum_eq hslead p
  exact ⟨e, (centerInverseLambdaExpansion_iff F x e).mpr ⟨s, p, hslead, hsunit, hval, he⟩⟩

/-- Every polynomial in the equivariant parameters `λ` and `z` is the value at
`λ` of a polynomial with Laurent-polynomial coefficients obtained by sending
`λ` to the polynomial variable and `z` to the central monomial `T 1`. -/
theorem exists_polynomial_value_eq_algebraMap (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ q : MvPolynomial Bool ℂ,
      ∃ p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
          algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) q := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  set zc : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
      (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩ with hzc
  set θ : MvPolynomial Bool ℂ →ₐ[ℂ]
      Polynomial (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
    MvPolynomial.aeval (fun b => cond b Polynomial.X (Polynomial.C zc)) with hθ
  intro q
  exact ⟨(θ q).map (Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom,
    polynomial_map_aeval_eval₂_eq_algebraMap F q⟩

/-- Every product of nonzero homogeneous polynomials in `λ` and `z` is the value
at `λ` of a central polynomial denominator with unit leading coefficient, obtained
by sending `λ` to the polynomial variable and `z` to the central monomial `T 1`. -/
theorem exists_polynomial_center_isUnit_leadingCoeff_value_eq_of_mem_closure
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ d ∈ Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n},
      ∃ s : Polynomial (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
        IsUnit s.leadingCoeff ∧
        (s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
          algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) d := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  set zc : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
      (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩ with hzc
  set θ : MvPolynomial Bool ℂ →ₐ[ℂ]
      Polynomial (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
    MvPolynomial.aeval (fun b => cond b Polynomial.X (Polynomial.C zc)) with hθ
  have hmul : ∀ q₁ q₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (q₁ * q₂).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        q₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          q₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
    intro q₁ q₂
    have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
      intro a
      rw [localizedLambda_def]
      exact (Algebra.commutes (MvPolynomial.X true) (fixedDivisorBorelLaurentEvaluation F a)).symm
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf (q₁ * q₂),
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₁,
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₂, map_mul]
  intro d hd
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨hx0, n, hhx⟩ := hx
    exact ⟨θ x, isUnit_leadingCoeff_aeval_of_isHomogeneous_ne_zero F hx0 hhx,
      polynomial_map_aeval_eval₂_eq_algebraMap F x⟩
  | one =>
    exact ⟨1, by simp, by
      simp only [Polynomial.map_one, Polynomial.eval₂_one, map_one]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨sx, hsx, hvx⟩ := ihx
    obtain ⟨sy, hsy, hvy⟩ := ihy
    refine ⟨sx * sy, ?_, ?_⟩
    · by_cases h01 : (0 : Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) = 1
      · have hkey : ∀ x : Subalgebra.center ℂ
              (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)), x = 0 := by
          intro x
          calc x = x * 1 := (mul_one x).symm
            _ = x * 0 := by rw [← h01]
            _ = 0 := mul_zero x
        haveI : Subsingleton (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
          ⟨fun a b => by rw [hkey a, hkey b]⟩
        exact ⟨1, Subsingleton.elim _ _⟩
      · haveI : Nontrivial (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
          ⟨⟨1, 0, fun h => h01 h.symm⟩⟩
        have hne : sx.leadingCoeff * sy.leadingCoeff ≠ 0 :=
          (hsx.mul hsy).ne_zero
        rw [Polynomial.leadingCoeff_mul' hne]
        exact hsx.mul hsy
    · rw [Polynomial.map_mul, hmul, hvx, hvy, map_mul]

end HodgeAtoms
