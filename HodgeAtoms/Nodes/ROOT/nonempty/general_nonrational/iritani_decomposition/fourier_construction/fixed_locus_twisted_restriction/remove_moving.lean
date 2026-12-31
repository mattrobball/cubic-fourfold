module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_unique

public section
namespace HodgeAtoms
open QRR
open scoped TensorProduct

/-- At any Euler stage the sufficiently negative tail at infinity determines the
moving contribution. Subtracting it recovers the expansion at zero in every degree. -/
theorem bigJFixed_remove_moving
    {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J] [AddCommGroup H] [Module ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ)
    (f : EulerLoopStage ω degx pos H n)
    (a m : ℤ → EulerStage ω degx pos n ⊗[ℂ] H) :
    let scale (k : ℤ) := (LinearMap.mulRight ℂ
      (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
    let recurrent (g : ℤ → EulerStage ω degx pos n ⊗[ℂ] H) :=
      ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k : ℤ,
        g k = ∑ j ∈ s, c j • g (k - ((j : ℤ) + 1))
    recurrent (fun k => scale k (a k - eulerLoopCoeff ω degx pos H n k f)) →
    recurrent (fun k => scale k (m k)) →
    (∃ L : ℤ, ∀ k < L, a k = m k) →
    ∀ k, eulerLoopCoeff ω degx pos H n k f = a k - m k := by
  intro scale recurrent hj hm ht
  obtain ⟨L, hL⟩ := ht
  obtain ⟨K, hK⟩ := eulerLoopCoeff_bddBelow ω degx pos n f
  have he := bigJFixed_jump_unique _ _ hj hm (by
    refine ⟨min K L, fun k hk => ?_⟩
    rw [hK k (lt_min_iff.mp hk).1, sub_zero, hL k (lt_min_iff.mp hk).2])
  intro k
  have inv (w : EulerStage ω degx pos n ⊗[ℂ] H) : scale (-k) (scale k w) = w := by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y =>
      dsimp only [scale]
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mulRight_apply,
        LinearMap.mulRight_apply, mul_assoc, ← map_mul, ← LaurentPolynomial.T_add,
        add_neg_cancel, LaurentPolynomial.T_zero, map_one, mul_one]
  have h := congrArg (scale (-k)) (congrFun he k)
  rw [inv, inv] at h
  exact (sub_sub_cancel _ _).symm.trans (congrArg (a k - ·) h)

end HodgeAtoms
