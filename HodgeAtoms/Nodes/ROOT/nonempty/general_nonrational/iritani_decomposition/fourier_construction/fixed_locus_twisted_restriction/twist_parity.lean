module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section
namespace HodgeAtoms
open QRR

/-- The final Koszul twist allows each ordered word to be paired with the
even and odd parts of the supported last insertion separately. -/
theorem bigJFixed_twist_parity {Γ J I : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ →+ ℤ) (n : ℕ)
    (δ : I → ℕ) (x : EulerStage ω degx pos n) (v : I → LaurentPolynomial ℂ)
    (c : I → Polynomial ℂ) :
    let a := laurentToEulerStage ω degx pos n
    let twist := fun d : ℕ => eulerStageTwist ω degx pos degΓ (d : ℤ) n
    (∑ i, twist (δ i) (x * a (v i)) * a (c i).toLaurent) =
      ∑ d ∈ Finset.range 2, twist d x *
        a (∑ i, v i * (if δ i % 2 = d then c i else 0).toLaurent) := by
  intro a twist
  have ht (d : ℕ) : twist d x = twist (d % 2) x := by
    have h : (eulerKoszulTwist degx degΓ (d : ℤ)).toLinearMap =
        (eulerKoszulTwist degx degΓ ((d % 2 : ℕ) : ℤ)).toLinearMap := by
      rw [← laurentPolyGrading_koszulTwist, ← laurentPolyGrading_koszulTwist]
      apply (laurentPolyGrading degΓ degx).linearMap_ext
      intro k u hu
      rw [TauCeti.InternalGrading.koszulTwist_apply_of_mem _ hu,
        TauCeti.InternalGrading.koszulTwist_apply_of_mem _ hu]
      have hd : Even ((d : ℤ) - ((d % 2 : ℕ) : ℤ)) := ⟨(d : ℤ) / 2, by omega⟩
      rw [(Int.negOnePow_eq_iff _ _).mpr (show Even ((d : ℤ) * k - ((d % 2 : ℕ) : ℤ) * k) by
        rw [← sub_mul]; exact hd.mul_right k)]
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective (I := novikovFiltration ω degx pos n) x
    unfold twist
    rw [eulerStageTwist_mk, eulerStageTwist_mk]
    exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun h u)
  simp only [map_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (δ i % 2) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_]
  · rw [if_pos rfl, map_mul, ht, map_mul, mul_assoc]
    rw [show twist (δ i) (a (v i)) = a (v i) from
      eulerStageTwist_laurentToEulerStage ω degx pos degΓ _ n _]
  · intro d _ hd
    simp [Ne.symm hd]

end HodgeAtoms
