module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.tangent
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public section

namespace HodgeAtoms

/-- The left bulk derivative of a series whose expansion at infinity is the
tangent coefficient of the unit input: multiplication by `z` and by the left
Fourier coefficient at `a` shifts the expansion to the tangent coefficient of
the single monomial input `X^k` at `a.1`, under the string equation, the
degree-zero unit insertion, the unstable two-point vanishing, graded neighbour
symmetry, and first-insertion homogeneity of the correlators. -/
@[blueprint "master_fourier_dressed_series_bulk_derivative_general"]
theorem borelDressedSeries_bulk_derivative {N : ℕ} {F D : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D]
    [Module (Polynomial ℂ) (BorelCohomologyRing F ℂ)]
    (bulk : (Fin N ×ₗ ℕ) → BorelCohomologyRing F ℂ) (odd : (Fin N ×ₗ ℕ) → Bool)
    (b : Fin N → BorelCohomologyRing F ℂ) (oddb : Fin N → Bool)
    (B : BorelCohomologyRing F ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing F ℂ))
    (cor : D → ℕ → List (BorelCohomologyRing F ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing F ℂ))
    (oneIdx : Fin N) (honeOdd : oddb oneIdx = false)
    (hS1 : ∀ (d : D) (k : ℕ) (x : BorelCohomologyRing F ℂ)
        (w : List (BorelCohomologyRing F ℂ)),
      cor d (k + 1) (b oneIdx :: x :: w) = cor d k (x :: w))
    (hS0 : ∀ (d : D) (x : BorelCohomologyRing F ℂ)
        (w : List (BorelCohomologyRing F ℂ)),
      cor d 0 (b oneIdx :: x :: w) = if d = 0 ∧ w = [] then B x else 0)
    (hS2 : ∀ (k : ℕ) (x : BorelCohomologyRing F ℂ), cor 0 k [x] = 0)
    (hP : ∀ (d : D) (k : ℕ) (pre : List (BorelCohomologyRing F ℂ))
        (l₁ : List (Fin N ×ₗ ℕ)) (x y : Fin N ×ₗ ℕ) (l₂ : List (Fin N ×ₗ ℕ)),
      cor d k (pre ++ (l₁ ++ x :: y :: l₂).map bulk) =
        ((-1 : Polynomial ℂ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          cor d k (pre ++ (l₁ ++ y :: x :: l₂).map bulk))
    (hfirst : ∀ (d : D) (k : ℕ) (p : Polynomial ℂ)
        (x : BorelCohomologyRing F ℂ) (xs : List (BorelCohomologyRing F ℂ)),
      cor d k ((p • x) :: xs) = p • cor d k (x :: xs))
    (a : Fin N ×ₗ ℕ)
    (hbulka : bulk a = (Polynomial.X : Polynomial ℂ) ^ a.2 • b a.1)
    (hodda : odd a = oddb a.1)
    (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
    (hf : ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m)
      (fundamentalSolutionTangentCoefficient B bulk odd cor b oddb
        (fun d' m' => if d' = 0 ∧ m' = 0 then
          Finsupp.single (oneIdx, 0) (1 : Polynomial ℂ) else 0)
        d m)) :
    ∀ (d : D) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      BorelLoopExpansionAtInfinity F ℂ
        ((fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m) •
          (localizedZ F * f d (m + Finsupp.single a 1)))
        (fundamentalSolutionTangentCoefficient B bulk odd cor b oddb
          (fun d' m' => if d' = 0 ∧ m' = 0 then
            Finsupp.single (a.1, 0) ((Polynomial.X : Polynomial ℂ) ^ a.2) else 0)
          d m) := by
  intro d m
  have hf' : ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m)
      (fundamentalSolutionTangentCoefficient B bulk odd cor b oddb
        (fun d' m' => if d' = 0 ∧ m' = 0 then
          Finsupp.single (oneIdx, 0) ((Polynomial.X : Polynomial ℂ) ^ 0) else 0)
        d m) := by
    intro d m
    simpa [pow_zero] using hf d m
  have hz := borelLoopExpansionAtInfinity_z_mul F ℂ (hf' d (m + Finsupp.single a 1))
  have hzs := borelLoopExpansionAtInfinity_zsmul F ℂ
    (fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m) hz
  have hseq : (fun i => (fourierLeftBulkCoefficient
        (fun c => if odd c then (1 : ℤ) else 0) a m) •
        fundamentalSolutionTangentCoefficient B bulk odd cor b oddb
          (fun d' m' => if d' = 0 ∧ m' = 0 then
            Finsupp.single (oneIdx, 0) ((Polynomial.X : Polynomial ℂ) ^ 0) else 0)
          d (m + Finsupp.single a 1) (i - 1)) =
      (fun i => fundamentalSolutionTangentCoefficient B bulk odd cor b oddb
          (fun d' m' => if d' = 0 ∧ m' = 0 then
            Finsupp.single (a.1, 0) ((Polynomial.X : Polynomial ℂ) ^ a.2) else 0)
          d m i) := by
    funext i
    have h := fundamentalSolutionTangentCoefficient_bulk_derivative B bulk odd cor
      b oddb oneIdx honeOdd hS1 hS0 hS2 hP hfirst a a.1 a.2 hbulka hodda d m i
    rw [← h]
    exact (Int.cast_smul_eq_zsmul (Polynomial ℂ)
      (fourierLeftBulkCoefficient (fun c => if odd c then (1 : ℤ) else 0) a m) _).symm
  rw [hseq] at hzs
  rw [localizedZ_def]
  exact hzs

end HodgeAtoms
