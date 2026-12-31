module

public import TauCeti.RingTheory.PicardGroup.Contraction

public section
open TensorProduct Module
namespace HodgeAtoms
variable {R L M : Type} [CommRing R] [AddCommGroup L] [AddCommGroup M] [Module R L] [Module R M]
  [Module.Invertible R L] [Module.Invertible R M]

/-- Some functional on a line remains nonzero modulo a given proper ideal. -/
theorem bigJFixed_dual_nonzero (L : Type) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] (I : Ideal R) (h : I ≠ ⊤) :
    ∃ (f : L →ₗ[R] R) (x : L), f x ∉ I := by
  by_contra! he
  have H (z : Dual R L ⊗[R] L) : contractLeft R L z ∈ I := by
    induction z using TensorProduct.inductionOn with
    | tmul f x => exact he f x
    | add x y hx hy => rw [map_add]; exact I.add_mem hx hy
  obtain ⟨z,hz⟩ := (Module.Invertible.bijective (R := R) (M := L)).surjective 1
  exact h ((Ideal.eq_top_iff_one I).mpr (hz ▸ H z))

/-- Independence of two tangent vectors over a field, with the first vector on
one of the axes, implies nonvanishing of their mixed product. -/
theorem bigJFixed_mixed_unit {K : Type} [Field K] (x y z w : K)
    (h : x * y = 0) (hi : ∀ a b : K, a*x = b*z → a*y = b*w → a = 0 ∧ b = 0) :
    x*w + y*z ≠ 0 := by
  intro he
  have hd : x*w = y*z := by
    rcases mul_eq_zero.mp h with hx | hy
    · rw [hx, zero_mul, zero_add] at he
      rw [hx, zero_mul, he]
    · rw [hy, zero_mul, add_zero] at he
      rw [hy, zero_mul, he]
  have hz := (hi z x (mul_comm _ _) ((mul_comm _ _).trans hd.symm)).2
  have hw := (hi w y ((mul_comm _ _).trans hd) (mul_comm _ _)).2
  exact one_ne_zero (hi 1 0 (by simp [hz]) (by simp [hw])).1

/-- A mixed derivative tensor generates the product line when the coordinate
vectors in every nonzero dual evaluation are independent and the first is axial. -/
theorem bigJFixed_tensor_generator (x y : L) (z w : M)
    (h : ∀ (I : Ideal R) [I.IsMaximal] (f : L →ₗ[R] R) (g : M →ₗ[R] R),
      (∃ u, f u ∉ I) → (∃ v, g v ∉ I) →
      let q := Ideal.Quotient.mk I
      q (f x) * q (f y) = 0 ∧
      ∀ a b : R ⧸ I, a * q (f x) = b * q (g z) → a * q (f y) = b * q (g w) →
        a = 0 ∧ b = 0) :
    ∃ e : R ≃ₗ[R] (L ⊗[R] M), e 1 = x ⊗ₜ[R] w + y ⊗ₜ[R] z := by
  let t := x ⊗ₜ[R] w + y ⊗ₜ[R] z
  let E := Module.Dual.eval R (L ⊗[R] M) t
  have H : LinearMap.range E = ⊤ := by
    by_contra hh
    obtain ⟨I,hm,hle⟩ := Ideal.exists_le_maximal (LinearMap.range E) hh
    let _ := Ideal.Quotient.field I
    obtain ⟨f,u,hf⟩ := bigJFixed_dual_nonzero L I hm.ne_top
    obtain ⟨g,v,hg⟩ := bigJFixed_dual_nonzero M I hm.ne_top
    obtain ⟨ha,hi⟩ := h I f g ⟨u,hf⟩ ⟨v,hg⟩
    let F := (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map f g)
    have he : E F ∈ I := hle ⟨F,rfl⟩
    have h' : f x * g w + f y * g z ∈ I := by
      change F t ∈ I at he
      simpa [F,t] using he
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr h'
    rw [map_add, map_mul, map_mul] at h0
    exact bigJFixed_mixed_unit _ _ _ _ ha hi h0
  obtain ⟨ξ,hξ⟩ := (LinearMap.range_eq_top.mp H) 1
  let l := LinearMap.toSpanSingleton R (L ⊗[R] M) t
  have hs : Function.Surjective l := fun y => ⟨ξ y, Module.Invertible.apply_smul_eq_self
    (x := t) (ξ := ξ) hξ y⟩
  exact ⟨LinearEquiv.ofBijective l (Module.Invertible.bijective_of_surjective hs), one_smul R t⟩
end HodgeAtoms
