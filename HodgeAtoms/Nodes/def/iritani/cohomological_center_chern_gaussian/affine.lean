module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.center_linear
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.inverse_lambda_mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

/-- One input: the expansion at `1 / λ = 0` and the center transform of
`(θ z + a + c λ) x`, for a central class `a` and complex numbers `θ` and `c`. -/
private theorem centerChernGaussian_affine_one (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r)
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (a : OrdinaryCohomologyRing F ℂ) (θ c : ℂ),
      LaurentPolynomial.C a ∈ Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) →
      CenterInverseLambdaExpansion F x e →
      ∃ e', CenterInverseLambdaExpansion F
          ((θ • localizedZ F + embedOrdinaryToLocalized F a + c • localizedLambda F) * x) e' ∧
        ∀ (j : Fin (r - 1)) (m : ℤ), (cohomologicalCenterChernGaussian F r hr j ch e').coeff m =
          LaurentPolynomial.C a * (cohomologicalCenterChernGaussian F r hr j ch e).coeff m +
          θ • (LaurentPolynomial.T 1 * (cohomologicalCenterChernGaussian F r hr j ch e).coeff m) +
          c • (lambdaPhase r j • (cohomologicalCenterChernGaussian F r hr j ch e).coeff (m + 1) +
            (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) •
              (LaurentPolynomial.T 1 * (cohomologicalCenterChernGaussian F r hr j ch e).coeff m) +
            (1 / ((r : ℂ) - 1)) • ((ch ⟨0, by omega⟩).val *
              (cohomologicalCenterChernGaussian F r hr j ch e).coeff m)) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x e a θ c ha hx
  let P := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let ea : LaurentSeries P := e.map (AddMonoidHom.mulLeft (LaurentPolynomial.C a : P))
  let et : LaurentSeries P := e.map (AddMonoidHom.mulLeft (LaurentPolynomial.T 1 : P))
  let el : LaurentSeries P := HahnSeries.single (-1) (1 : P) * e
  have hea : ∀ n, ea.coeff n = LaurentPolynomial.C a * e.coeff n := fun n => rfl
  have het : ∀ n, et.coeff n = LaurentPolynomial.T 1 * e.coeff n := fun n => rfl
  have hel : ∀ n, el.coeff n = e.coeff (n + 1) := fun n => by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : P)) (x := e) (a := n + 1) (b := -1)
    rw [show n + 1 + -1 = n by ring, one_mul] at h
    exact h
  have h1 := centerInverseLambdaExpansion_laurent_mul F (LaurentPolynomial.C a) x e ea hea hx
  have h2 := centerInverseLambdaExpansion_laurent_mul F (LaurentPolynomial.T 1) x e et het hx
  have h3 := centerInverseLambdaExpansion_lambda_mul F x e el hel hx
  have h4 := centerInverseLambdaExpansion_add_smul F _ _ _ _ c
    (centerInverseLambdaExpansion_add_smul F _ _ _ _ θ h1 h2) h3
  have hz : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) = localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    simp only [Nat.cast_one, pow_one] at h
    exact h.trans (localizedZ_def F).symm
  have hx' : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C a) * x +
        θ • (fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) * x) +
        c • (localizedLambda F * x) =
      (θ • localizedZ F + embedOrdinaryToLocalized F a + c • localizedLambda F) * x := by
    rw [hz, (fixedDivisorBorelLaurentEvaluation_spec F).1, add_mul, add_mul, smul_mul_assoc,
      smul_mul_assoc, add_comm (embedOrdinaryToLocalized F a * x)]
  refine ⟨ea + θ • et + c • el, hx' ▸ h4, fun j m => ?_⟩
  have hT : (LaurentPolynomial.T 1 : P) ∈ Subalgebra.center ℂ P :=
    Subalgebra.mem_center_iff.mpr fun b => (LaurentPolynomial.commute_T 1 b).eq.symm
  rw [(cohomologicalCenterChernGaussian_linear F r hr j ch).1,
    (cohomologicalCenterChernGaussian_linear F r hr j ch).1,
    (cohomologicalCenterChernGaussian_linear F r hr j ch).2,
    (cohomologicalCenterChernGaussian_linear F r hr j ch).2,
    HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
    cohomologicalCenterChernGaussian_center_mul F r hr j ch ⟨_, ha⟩ e ea hea,
    cohomologicalCenterChernGaussian_center_mul F r hr j ch ⟨_, hT⟩ e et het,
    cohomologicalCenterChernGaussian_inverseLambdaMul F r hr j ch e el hel]

/-- A finite sum over the fibre of `coord` of an affine combination of three finite families. -/
private theorem finsum_affine {D R : Type} [Ring R] [Algebra ℂ R] (t t1 t2 t3 : D → R)
    (α β : ℂ) (b : R) (h : ∀ d, t d = α • t1 d + b * t2 d + β • t3 d)
    (h1 : (Function.support t1).Finite) (h2 : (Function.support t2).Finite)
    (h3 : (Function.support t3).Finite) :
    (Function.support t).Finite ∧
      α • (∑ᶠ d, t1 d) + b * (∑ᶠ d, t2 d) + β • (∑ᶠ d, t3 d) = ∑ᶠ d, t d := by
  have k1 : (Function.support fun d => α • t1 d).Finite :=
    h1.subset fun d hd h0 => hd (by simp [h0])
  have k2 : (Function.support fun d => b * t2 d).Finite :=
    h2.subset fun d hd h0 => hd (by simp [h0])
  have k3 : (Function.support fun d => β • t3 d).Finite :=
    h3.subset fun d hd h0 => hd (by simp [h0])
  have k12 : (Function.support fun d => α • t1 d + b * t2 d).Finite :=
    (k1.union k2).subset (Function.support_add _ _)
  have ht : t = fun d => α • t1 d + b * t2 d + β • t3 d := funext h
  refine ⟨ht ▸ (k12.union k3).subset (Function.support_add _ _), ?_⟩
  rw [ht, finsum_add_distrib k12 k3, finsum_add_distrib k1 k2, smul_finsum' α h1,
    mul_finsum' _ b h2, smul_finsum' β h3]

open scoped Classical in
/-- **The center transform of an affine multiple.** Let `cz` be the center Fourier coefficients of
the family `y`, computed from expansions at `1 / λ = 0`. For central classes `a m`, complex numbers
`c m`, `θ d m` and `θ' (coord d) m = θ d m`, the family `(θ z + a + c λ) y` has the center Fourier
coefficients obtained by the operators `z`, `a` and
`c (λ_j · shift + ((l + r/2) z + c₁) / (r - 1))`. -/
@[blueprint "cohomological_center_chern_gaussian.affine"]
theorem cohomologicalCenterChernGaussian_affine (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r)
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    {D L M M' : Type} (coord : D → L) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (y : D → M → LocalizedBorelLoopCohomology F ℂ)
      (cz : Fin (r - 1) → L × ℤ → M → ℤ → OrdinaryCohomologyRing F ℂ)
      (series : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ d m, CenterInverseLambdaExpansion F (y d m) (series d m)) →
      (∀ j (l : L × ℤ) m z,
        let term (d : D) := if coord d = l.1 then
          ((cohomologicalCenterChernGaussian F r hr j ch (series d m)).coeff l.2).coeff z else 0
        (Function.support term).Finite ∧ cz j l m z = ∑ᶠ d, term d) →
      ∀ (σ : M' → M) (a : M' → OrdinaryCohomologyRing F ℂ) (c : M' → ℂ)
        (θ : D → M' → ℂ) (θ' : L → M' → ℂ) (c₁ : OrdinaryCohomologyRing F ℂ),
        (∀ m, LaurentPolynomial.C (a m) ∈
          Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
        (ch ⟨0, by omega⟩).val = LaurentPolynomial.C c₁ →
        (∀ d m, θ' (coord d) m = θ d m) →
        ∃ series' : D → M' → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
          (∀ d m, CenterInverseLambdaExpansion F
            ((θ d m • localizedZ F + embedOrdinaryToLocalized F (a m) +
              c m • localizedLambda F) * y d (σ m)) (series' d m)) ∧
          ∀ j (l : L × ℤ) m z,
            let term (d : D) := if coord d = l.1 then
              ((cohomologicalCenterChernGaussian F r hr j ch (series' d m)).coeff l.2).coeff z else 0
            (Function.support term).Finite ∧
              (θ' l.1 m + c m * (((l.2 : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1))) •
                  cz j l (σ m) (z - 1) +
                (a m + (c m / ((r : ℂ) - 1)) • c₁) * cz j l (σ m) z +
                (c m * lambdaPhase r j) • cz j (l.1, l.2 + 1) (σ m) z = ∑ᶠ d, term d := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro y cz series hseries hcz σ a c θ θ' c₁ ha hc₁ hθ
  choose series' h1 h2 using fun d m =>
    centerChernGaussian_affine_one F r hr ch (y d (σ m)) (series d (σ m)) (a m) (θ d m) (c m)
      (ha m) (hseries d (σ m))
  refine ⟨series', h1, fun j l m z => ?_⟩
  obtain ⟨f1, s1⟩ := hcz j l (σ m) (z - 1)
  obtain ⟨f2, s2⟩ := hcz j l (σ m) z
  obtain ⟨f3, s3⟩ := hcz j (l.1, l.2 + 1) (σ m) z
  rw [s1, s2, s3]
  refine finsum_affine _ _ _ _ _ _ _ (fun d => ?_) f1 f2 f3
  by_cases hd : coord d = l.1
  · simp only [ite_eq_left hd]
    rw [h2 d m j l.2, hc₁, ← hd, hθ]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T,
      LaurentPolynomial.coeff_C_mul, smul_add, smul_smul, add_smul, add_mul, smul_mul_assoc]
    rw [mul_one_div]
    abel
  · simp only [ite_eq_right hd, smul_zero, mul_zero, add_zero]

end HodgeAtoms
