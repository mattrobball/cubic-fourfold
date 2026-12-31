module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.divisor_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fixed_recurrences
import Mathlib.Algebra.Polynomial.AlgebraMap

public section

namespace HodgeAtoms

/-- A divisor relation clears negative modes on a fixed component, before any rational
representative of the solution has been chosen. -/
theorem genusZeroFundamentalSolution_signed_recurrence
    {Y F : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (f : C(F, Y))
    (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
    {D I Idx : Type*} [Zero D] [LinearOrder I]
    (d : D) (m : I →₀ ℕ) (s : Finset Idx) (k i : Idx → ℕ) (c : Idx → Polynomial ℂ)
    (p : Polynomial ℂ) (hp : p ≠ 0) (E : BorelCohomologyRing Y ℂ) (N : ℕ)
    (hn : (Polynomial.aeval (borelLambda F ℂ) p -
      borelCohomologyRingPullback (R := ℂ) f hf E) ^ N = 0)
    (plus : Bool) (K : Finset ℕ) (e : ℕ) (r : ℕ → ℕ) :
    let L : ℕ → MvPolynomial Bool ℂ := fun j =>
      if plus then MvPolynomial.X true + (j : ℂ) • MvPolynomial.X false
      else MvPolynomial.X true - (j : ℂ) • MvPolynomial.X false
    let ev := Polynomial.aeval (R := ℂ) (borelLambda F ℂ)
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        (MvPolynomial.X false ^ e * ∏ j ∈ K, L j ^ r j) =
      ∑ j ∈ s, Polynomial.monomial (k j) (ev (c j) * ev p ^ i j) →
    let H := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (bulk : I → H) (odd : I → Bool)
      (cor : D → ℕ → List H → Module.Dual (Polynomial ℂ) H) (v : H) (vOdd : Bool),
      (∀ x u y, B (x * u) y = B x (u * y)) →
      (∀ q : ℕ, ∀ xs : List H, xs.length = m.toMultiset.toList.length + 1 →
        ∀ b : H, ∑ j ∈ s, c j * cor d (q + k j) xs (E ^ (i j + 1) * b) = 0) →
      let a := genusZeroFundamentalSolution B bulk odd cor v vOdd d m
      let b : ℤ → H := fun t => if t = 0 then a 0 else if t < 0 then a (-t).toNat else 0
      ∀ t : ℤ, t < 0 →
        (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
          (MvPolynomial.X false ^ (e * N) * ∏ j ∈ K, L j ^ (r j * N))).sum
          (fun j x => x * borelCohomologyRingPullback (R := ℂ) f hf (b (t - j))) = 0 := by
  intro L ev hfac H
  let _ : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro B bulk odd cor v vOdd hB h a bseq
  let ρ := borelCohomologyRingPullback (R := ℂ) f hf
  have hφ (b : Polynomial ℂ) (x : H) : ρ (b • x) = ev b * ρ x := by
    change ρ (Polynomial.aeval (borelLambda Y ℂ) b * x) = _
    rw [map_mul, ← Polynomial.aeval_algHom_apply, borelCohomologyRingPullback_lambda]
  have hE : IsRightRegular (ρ E) := by
    have hh := borelLambda_aeval_sub_nilpotent_isRightRegular F htriv p hp (ev p - ρ E) N hn
    change IsRightRegular (ev p - (ev p - ρ E)) at hh
    rwa [sub_sub_cancel] at hh
  have hr := genusZeroFundamentalSolution_divisor_convolution B bulk odd cor v vOdd d m
    s k i c E ρ.toRingHom ev.toRingHom hφ hB hE
    (fun j x => borelLambda_aeval_commute F (c j) x)
    (ev p) (borelLambda_aeval_commute F p) N hn h
  have heq : MvPolynomial.X false ^ (e * N) * ∏ j ∈ K, L j ^ (r j * N) =
      (MvPolynomial.X false ^ e * ∏ j ∈ K, L j ^ r j) ^ N := by
    simp only [mul_pow, pow_mul, Finset.prod_pow]
  intro t ht
  rw [heq, map_pow, hfac]
  exact hr t ht

/-- Detect the signed poles of a restricted solution directly from a
relation on divisor insertions. The normal class can differ from the
specified polynomial in λ by a nilpotent element. -/
theorem genusZeroFundamentalSolution_poles_of_divisor_relation
    {Y F : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (f : C(F, Y))
    (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
    {D I Idx : Type*} [Zero D] [LinearOrder I]
    (d : D) (m : I →₀ ℕ) (s : Finset Idx) (k i : Idx → ℕ) (c : Idx → Polynomial ℂ)
    (p : Polynomial ℂ) (hp : p ≠ 0) (E : BorelCohomologyRing Y ℂ) (N : ℕ)
    (hn : (Polynomial.aeval (borelLambda F ℂ) p -
      borelCohomologyRingPullback (R := ℂ) f hf E) ^ N = 0)
    (plus : Bool) (K : Finset ℕ) (hK : 0 ∉ K) (e : ℕ) (r : ℕ → ℕ) :
    let L : ℕ → MvPolynomial Bool ℂ := fun j =>
      if plus then MvPolynomial.X true + (j : ℂ) • MvPolynomial.X false
      else MvPolynomial.X true - (j : ℂ) • MvPolynomial.X false
    let ev := Polynomial.aeval (R := ℂ) (borelLambda F ℂ)
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        (MvPolynomial.X false ^ e * ∏ j ∈ K, L j ^ r j) =
      ∑ j ∈ s, Polynomial.monomial (k j) (ev (c j) * ev p ^ i j) →
    let H := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (bulk : I → H) (odd : I → Bool)
      (cor : D → ℕ → List H → Module.Dual (Polynomial ℂ) H) (v : H) (vOdd : Bool),
      (∀ x u y, B (x * u) y = B x (u * y)) →
      (∀ q : ℕ, ∀ xs : List H, xs.length = m.toMultiset.toList.length + 1 →
        ∀ b : H, ∑ j ∈ s, c j * cor d (q + k j) xs (E ^ (i j + 1) * b) = 0) →
      let a := genusZeroFundamentalSolution B bulk odd cor v vOdd d m
      ∀ w : LocalizedBorelLoopCohomology Y ℂ, BorelLoopExpansionAtInfinity Y ℂ w
        (fun t : ℤ => if t = 0 then a 0 else if t < 0 then a (-t).toNat else 0) →
      ∀ l : ℕ, 0 < l → HasPoleAlongHomogeneousParameter F (L l)
        (localizedBorelPullback (R := ℂ) f hf w) → l ∈ K := by
  intro L ev hfac H
  let _ : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro B bulk odd cor v vOdd hB h a w hw
  refine pole_support_of_fixed_recurrences F htriv f hf w _ hw plus K hK (e * N)
    (fun j => r j * N) ?_
  exact genusZeroFundamentalSolution_signed_recurrence htriv f hf d m s k i c p hp E N hn
    plus K e r hfac B bulk odd cor v vOdd hB h

end HodgeAtoms
