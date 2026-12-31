module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace HodgeAtoms

/-- Four linear forms cutting out a vanishing plane. -/
@[blueprint "cubic_plane_linear_forms"]
theorem cubicPlaneLinearForms (F : MvPolynomial (Fin 6) ℂ) (hF : F.IsHomogeneous 3)
    (p v : Fin 6 → ℂ) (hp : p ≠ 0) (hindep : ¬ ∃ a : ℂ, v = a • p)
    (hvanish : ∀ a b : ℂ, MvPolynomial.eval (a • p + b • v) F = 0) :
    ∃ ell : Fin 4 → MvPolynomial (Fin 6) ℂ,
      (∀ i, (ell i).IsHomogeneous 1) ∧ LinearIndependent ℂ ell ∧
      (∀ i, MvPolynomial.eval p (ell i) = 0) ∧ F ∈ Ideal.span (Set.range ell) := by
  -- A coordinate where `p` is nonzero, and a second coordinate where the
  -- `2 × 2` determinant of `p, v` is nonzero.
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (funext fun k => by simp [h k])
  obtain ⟨j, hj⟩ : ∃ j, p i * v j - p j * v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hindep
    refine ⟨v i / p i, ?_⟩
    funext k
    have hk := h k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm (v k) (p i), mul_comm (v i) (p k)]
    exact sub_eq_zero.mp hk
  set D : ℂ := p i * v j - p j * v i with hDdef
  have hD : D ≠ 0 := hj
  have hij : i ≠ j := by
    intro h
    subst h
    rw [hDdef] at hD
    simp at hD
  -- Cross-product coefficients: the form `L k` vanishes at both `p` and `v`.
  set c₁ : Fin 6 → ℂ := fun k => p j * v k - p k * v j with hc₁def
  set c₂ : Fin 6 → ℂ := fun k => p k * v i - p i * v k with hc₂def
  set L : Fin 6 → MvPolynomial (Fin 6) ℂ := fun k =>
    MvPolynomial.C (c₁ k) * MvPolynomial.X i + MvPolynomial.C (c₂ k) * MvPolynomial.X j
      + MvPolynomial.C D * MvPolynomial.X k with hLdef
  -- Enumerate the four remaining coordinates.
  have hcard : Fintype.card {k // k ≠ i ∧ k ≠ j} = 4 := by
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun k : Fin 6 => k ≠ i ∧ k ≠ j)
        = Finset.univ \ {i, j} := by
      ext k
      simp
    rw [hset, Finset.card_sdiff]
    simp [hij]
  set e : Fin 4 ≃ {k // k ≠ i ∧ k ≠ j} := (Fintype.equivFinOfCardEq hcard).symm with hedef
  set ell : Fin 4 → MvPolynomial (Fin 6) ℂ := fun t => L (e t).val with helldef
  have hLhom : ∀ k, (L k).IsHomogeneous 1 := by
    intro k
    simp only [hLdef]
    exact (((MvPolynomial.isHomogeneous_X (R := ℂ) i).C_mul _).add
      ((MvPolynomial.isHomogeneous_X (R := ℂ) j).C_mul _)).add
      ((MvPolynomial.isHomogeneous_X (R := ℂ) k).C_mul _)
  have hLevalp : ∀ k, MvPolynomial.eval p (L k) = 0 := by
    intro k
    simp only [hLdef, hc₁def, hc₂def, hDdef, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hindep : LinearIndependent ℂ ell := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t₀
    set q : Fin 6 → ℂ := Pi.single (e t₀).val 1 with hqdef
    have hqi : q i = 0 := Pi.single_eq_of_ne (Ne.symm (e t₀).property.1) 1
    have hqj : q j = 0 := Pi.single_eq_of_ne (Ne.symm (e t₀).property.2) 1
    have hqk : ∀ t, q (e t).val = if t = t₀ then 1 else 0 := by
      intro t
      by_cases ht : t = t₀
      · subst ht
        simp [hqdef, Pi.single_eq_same]
      · have hne : (e t).val ≠ (e t₀).val :=
          fun h => ht (e.injective (Subtype.ext h))
        simp [hqdef, Pi.single_eq_of_ne hne, ht]
    have hval : ∀ t, MvPolynomial.aeval q (ell t) = if t = t₀ then D else 0 := by
      intro t
      have hexp : MvPolynomial.aeval q (ell t)
          = c₁ (e t).val * q i + c₂ (e t).val * q j + D * q (e t).val := by
        simp [helldef, hLdef]
      rw [hexp, hqi, hqj, hqk t]
      by_cases ht : t = t₀ <;> simp [ht]
    have hsum := congrArg (MvPolynomial.aeval q) hg
    simp only [map_sum, map_zero, map_smul, hval] at hsum
    have hgz : g t₀ * D = 0 := by
      simpa using hsum
    rcases mul_eq_zero.mp hgz with h | h
    · exact h
    · exact (hD h).elim
  set I : Ideal (MvPolynomial (Fin 6) ℂ) := Ideal.span (Set.range ell) with hIdef
  -- Substitute each variable `X k` (`k ≠ i, j`) by a combination of `X i, X j`;
  -- the map `ψ` is the identity modulo the ideal.
  set gfun : Fin 6 → MvPolynomial (Fin 6) ℂ :=
    fun k => MvPolynomial.X k - MvPolynomial.C (D⁻¹) * L k with hgdef
  set ψ : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.aeval gfun with hψdef
  have hψX : ∀ k, ψ (MvPolynomial.X k)
      = MvPolynomial.C (-(c₁ k * D⁻¹)) * MvPolynomial.X i
        + MvPolynomial.C (-(c₂ k * D⁻¹)) * MvPolynomial.X j := by
    intro k
    simp only [hψdef, MvPolynomial.aeval_X, hgdef, hLdef, mul_add, ← mul_assoc,
      ← MvPolynomial.C_mul, inv_mul_cancel₀ hD, MvPolynomial.C_1, one_mul]
    simp only [show ∀ a : ℂ, D⁻¹ * a = a * D⁻¹ from fun a => mul_comm _ _, map_neg, neg_mul]
    ring
  have hψX' : ∀ k, ψ (MvPolynomial.X k)
      = MvPolynomial.X k - MvPolynomial.C (D⁻¹) * L k := by
    intro k
    simp only [hψdef, MvPolynomial.aeval_X, hgdef]
  have hXmem : ∀ k, MvPolynomial.X k - ψ (MvPolynomial.X k) ∈ I := by
    intro k
    have hdiff : MvPolynomial.X k - ψ (MvPolynomial.X k)
        = MvPolynomial.C (D⁻¹) * L k := by
      rw [hψX' k, sub_sub_cancel]
    rw [hdiff]
    have hLi : L i = 0 := by
      simp only [hLdef, hc₁def, hc₂def, hDdef]
      rw [show p j * v i - p i * v j = -(p i * v j - p j * v i) by ring,
        show p i * v i - p i * v i = (0 : ℂ) by ring]
      simp only [map_neg, MvPolynomial.C_0, zero_mul, neg_mul]
      ring
    have hLj : L j = 0 := by
      simp only [hLdef, hc₁def, hc₂def, hDdef]
      rw [show p j * v j - p j * v j = (0 : ℂ) by ring,
        show p j * v i - p i * v j = -(p i * v j - p j * v i) by ring]
      simp only [map_neg, MvPolynomial.C_0, zero_mul, neg_mul]
      ring
    by_cases hki : k = i
    · rw [hki, hLi, mul_zero]
      exact zero_mem I
    by_cases hkj : k = j
    · rw [hkj, hLj, mul_zero]
      exact zero_mem I
    · push Not at hki hkj
      obtain ⟨t, ht⟩ : ∃ t, (e t).val = k :=
        ⟨e.symm ⟨k, hki, hkj⟩, by rw [Equiv.apply_symm_apply]⟩
      have hLk : L k = ell t := by
        rw [← ht]
      rw [hLk]
      apply Ideal.mul_mem_left
      exact Ideal.subset_span (Set.mem_range_self t)
  have hmem : ∀ P : MvPolynomial (Fin 6) ℂ, P - ψ P ∈ I := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
        have hCa : ψ (MvPolynomial.C a) = MvPolynomial.C a := by
          simp [hψdef]
        rw [hCa, sub_self]
        exact zero_mem I
    | add P Q ihP ihQ =>
        rw [map_add]
        have heq : P + Q - (ψ P + ψ Q) = (P - ψ P) + (Q - ψ Q) := by ring
        rw [heq]
        exact add_mem ihP ihQ
    | mul_X P k ihP =>
        rw [map_mul]
        have heq : P * MvPolynomial.X k - ψ P * ψ (MvPolynomial.X k)
            = P * (MvPolynomial.X k - ψ (MvPolynomial.X k))
              + ψ (MvPolynomial.X k) * (P - ψ P) := by ring
        rw [heq]
        apply add_mem
        · apply Ideal.mul_mem_left
          exact hXmem k
        · apply Ideal.mul_mem_left
          exact ihP
  have hψF : ψ F = 0 := by
    have : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
    apply MvPolynomial.funext
    intro x
    obtain ⟨a, b, ha, hb⟩ : ∃ a b : ℂ,
        a * p i + b * v i = x i ∧ a * p j + b * v j = x j := by
      refine ⟨(v j * x i - v i * x j) / D, (-p j * x i + p i * x j) / D, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD, hDdef]
        ring
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD, hDdef]
        ring
    have hcomp : ∀ P : MvPolynomial (Fin 6) ℂ,
        MvPolynomial.eval x (ψ P)
          = MvPolynomial.eval
              (fun k => MvPolynomial.eval x
                (MvPolynomial.X k - MvPolynomial.C (D⁻¹) * L k)) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [hψdef]
      | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
      | mul_X P k ihP =>
          simp [map_mul, hψX' k, ihP, MvPolynomial.eval_X]
    have hx : (fun k => MvPolynomial.eval x
        (MvPolynomial.X k - MvPolynomial.C (D⁻¹) * L k)) = (a • p + b • v) := by
      funext k
      simp only [hLdef, hc₁def, hc₂def, map_sub, MvPolynomial.eval_mul,
        MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← ha, ← hb]
      apply mul_left_cancel₀ hD
      rw [mul_sub, mul_inv_cancel_left₀ hD]
      ring
    rw [hcomp F, hx]
    simp [hvanish a b]
  refine ⟨ell, fun t => hLhom (e t).val, hindep, fun t => hLevalp (e t).val, ?_⟩
  have hFmem := hmem F
  rw [hψF, sub_zero] at hFmem
  exact hFmem

end HodgeAtoms
