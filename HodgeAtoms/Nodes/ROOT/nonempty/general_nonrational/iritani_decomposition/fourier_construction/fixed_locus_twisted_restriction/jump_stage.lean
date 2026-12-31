module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family

public section
namespace HodgeAtoms
open QRR
open scoped TensorProduct

/-- The jump between the two expansions, multiplied by lambda to the loop
exponent, satisfies a single backwards recurrence at each finite stage. -/
theorem bigJFixed_jump_stage
    {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J] [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (hω : ∀ n : ℕ, {d : Γ | ω d < (n : ℝ)}.Finite)
    (hpos : ∀ n : ℕ, {j : J | pos j ≤ n}.Finite)
    (e : Γ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (f : ∀ n, EulerLoopStage ω degx pos H n)
    (hf : HasInverseLambdaStageCoefficients ω degx pos e f)
    (u : Γ → (J →₀ ℕ) → ℤ → ℤ → H)
    (hu : ∀ d m k, (Function.support (u d m k)).Finite)
    (he : ∀ d m k, {a : ℤ | ((e d m).coeff (-a)).coeff k ≠ 0}.Finite)
    (hj : ∀ d m, ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ r k : ℤ,
      let diff (l : ℤ) := u d m l (r - l) - ((e d m).coeff (-(r - l))).coeff l
      diff k = ∑ j ∈ s, c j • diff (k - (j + 1 : ℤ))) (n : ℕ) :
    let a (k : ℤ) := ∑ᶠ (p : Γ × (J →₀ ℕ)) (l : ℤ),
      (eulerStageMonomial ω degx pos n p.1 p.2 *
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ] u p.1 p.2 k l
    let g (k : ℤ) := (LinearMap.mulRight ℂ
      (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
        (a k - eulerLoopCoeff ω degx pos H n k (f n))
    ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k : ℤ, g k = ∑ j ∈ s, c j • g (k - (j + 1 : ℤ)) := by
  classical
  intro a g
  obtain ⟨P, hP, _⟩ := stageFamily_finsum_eq_sum ω degx pos hω hpos n
    (fun p => u p.1 p.2 0) (fun p => hu p.1 p.2 0)
  let entry (p : Γ × (J →₀ ℕ)) (w : ℤ → H) :=
    ∑ᶠ l, (eulerStageMonomial ω degx pos n p.1 p.2 *
      laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ] w l
  have trunc (w : Γ × (J →₀ ℕ) → ℤ → H) :
      ∑ᶠ p, entry p (w p) = ∑ p ∈ P, entry p (w p) := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    by_contra h
    apply hp
    simp [entry, hP p h]
  let v (d : Γ) (m : J →₀ ℕ) (k l : ℤ) := ((e d m).coeff (-l)).coeff k
  let jump (p : Γ × (J →₀ ℕ)) (k : ℤ) := (LinearMap.mulRight ℂ
    (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
      (entry p (u p.1 p.2 k) - entry p (v p.1 p.2 k))
  have hg : g = fun k => ∑ p ∈ P, jump p k := by
    funext k
    have h₁ : a k = ∑ p ∈ P, entry p (u p.1 p.2 k) := trunc _
    have h₂ : eulerLoopCoeff ω degx pos H n k (f n) = ∑ p ∈ P, entry p (v p.1 p.2 k) :=
      (((hasInverseLambdaStageCoefficients_iff _ _ _ _ _).mp hf).2 n k).trans (trunc _)
    dsimp only [g]
    rw [h₁, h₂, ← Finset.sum_sub_distrib, map_sum]
  rw [hg]
  refine bigJFixed_jump_sum P jump fun p _ => ?_
  obtain ⟨s, c, h⟩ := hj p.1 p.2
  exact ⟨s, c, bigJFixed_jump_pair ω degx pos n (eulerStageMonomial ω degx pos n p.1 p.2)
    (u p.1 p.2) (v p.1 p.2) (hu p.1 p.2) (he p.1 p.2) s c h⟩

end HodgeAtoms
