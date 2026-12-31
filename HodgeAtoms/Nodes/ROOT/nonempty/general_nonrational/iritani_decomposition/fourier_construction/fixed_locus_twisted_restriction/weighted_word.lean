module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_parity

public section
open scoped TensorProduct
namespace HodgeAtoms
open QRR

/-- Expand the input word, preserving the order of the stage coefficients.
Only the parity of the last insertion affects the outer twist. -/
theorem bigJFixed_weighted_word
    {Γ Γ' J I : Type} [AddCommMonoid Γ'] [LinearOrder J]
    [Fintype I]
    (ω : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ' →+ ℤ)
    (C : ∀ m : ℕ, Γ → (Fin m → I) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (deg : I → ℕ) (n : ℕ)
    (d : Γ) (q : ℕ) (k : Fin q → ℕ) (k₀ : ℕ)
    (t : EulerLoopStage ω degx pos (I →₀ ℂ) n)
    (s : EulerStage ω degx pos n) (c : I → Polynomial ℂ) :
    let H := I →₀ ℂ
    let φ : Module.Basis I ℂ H := Finsupp.basisSingleOne
    let corr := fun (m : ℕ) (e : Γ) (a : Fin m → H) (l : Fin m → ℕ) =>
      ∑ x : Fin m → I, (∏ j, a j (x j)) • C m e x l
    let a := laurentToEulerStage ω degx pos n
    let factors := fun w : Fin q → I =>
        (List.ofFn fun j : Fin q =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr
              (eulerLoopCoeff ω degx pos H n (k j : ℤ) t) (w j))).prod
    let entry := fun i : I =>
      eulerStageCorrelator ω degx pos degΓ corr φ deg n d
        (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
          ((1 : EulerStage ω degx pos n) ⊗ₜ[ℂ] φ i))
        (Fin.snoc (α := fun _ => ℕ) k k₀)
    (∑ i, eulerStageTwist ω degx pos degΓ (deg i) n (s * entry i) * a (c i).toLaurent) =
      ∑ w : Fin q → I, ∑ r ∈ Finset.range 2,
        eulerStageTwist ω degx pos degΓ r n (s * factors w) *
          a (∑ i, C (q+1) d (Fin.snoc (α := fun _ => I) w i)
            (Fin.snoc (α := fun _ => ℕ) k k₀) * (if deg i % 2 = r then c i else 0).toLaurent) := by
  classical
  intro H φ corr a factors entry
  let v := fun (w : Fin q → I) (i : I) =>
    C (q+1) d (Fin.snoc (α := fun _ => I) w i) (Fin.snoc (α := fun _ => ℕ) k k₀)
  have he (i : I) : entry i = ∑ w, factors w * a (v w i) :=
    bigJFixed_last_word ω degx pos degΓ C deg n d q k i k₀ t
  simp only [he, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h := bigJFixed_twist_parity ω degx pos degΓ n deg (s * factors w) (v w) c
  simpa only [a, v, mul_assoc, map_sum, Finset.mul_sum] using h

end HodgeAtoms
