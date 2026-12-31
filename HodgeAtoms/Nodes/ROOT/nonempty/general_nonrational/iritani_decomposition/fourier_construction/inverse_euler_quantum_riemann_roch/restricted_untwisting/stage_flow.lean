module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.flow_reindexing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- The flow of the numerical correlators with an output, multiplied by the Novikov variables and
summed over the classes of bounded energy, is the flow of structure constants on words. -/
theorem stage_flow {R T I Γ : Type*} [CommRing R] [Ring T] [Fintype I] [AddCommMonoid Γ]
    [DecidableEq Γ] {B : ℕ} (D : T →+ T) (Φ : R →+* T)
    (hΦc : ∀ f s, Φ f * s = s * Φ f) (δ : R → R) (hδ : ∀ f, D (Φ f) = -Φ (δ f))
    (Dn : Finset Γ) (h0 : 0 ∈ Dn) (hDn : ∀ a b, a + b ∈ Dn → a ∈ Dn ∧ b ∈ Dn) (Q : Γ → T)
    (hQ0 : Q 0 = 1) (hQ : ∀ d, d ∉ Dn → Q d = 0) (hQm : ∀ a b, Q a * Q b = Q (a + b))
    (hQc : ∀ d s, Q d * s = s * Q d) (hQD : ∀ d x, D (Q d * x) = Q d * D x)
    (sp : Γ → Finset (Γ × Γ)) (hsp : ∀ d x, x ∈ sp d ↔ x.1 + x.2 = d)
    (N : ℕ) (hN1 : 1 ≤ N) (P : ℕ → I → I → R) (hPN : ∀ j a b, N < j → Φ (P j a b) = 0)
    (hPodd : ∀ j a b, Odd j → j ≠ 1 → P j a b = 0)
    (e : I → R) (pe : ℕ → I → R) (hpe : ∀ j a, pe j a = ∑ b, P j a b * e b)
    (G : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → ℕ × I → R) (L m : ℕ) (hm : m ≤ L)
    (hGB : ∀ n, n ≤ L + 1 → ∀ d ∈ Dn, ∀ w k o r, B ≤ k r → G n d w k o = 0)
    (sg : Finset (Fin m) → ℤ)
    (w : Fin m → I) (k : Fin m → ℕ) (q : ℕ) (b : I)
    (hG : ∀ d ∈ Dn, ∃ N₀, ∀ M, N₀ ≤ M → δ (G m d w k (q, b)) =
      ∑ j ∈ Finset.range M,
        (∑ μ, pe j μ * G (m + 1) d (Fin.cons (α := fun _ => I) μ w)
            (Fin.cons (α := fun _ => ℕ) j k) (q, b) -
          (∑ r, if 1 ≤ k r + j then ∑ μ, P j μ (w r) * G m d (Function.update w r μ)
              (Function.update k r (k r + j - 1)) (q, b) else 0) -
          (if 1 ≤ q + j then ∑ b', P j b b' * G m d w k (q + j - 1, b') else 0) +
          ∑ dd ∈ sp d, ∑ m' ∈ Finset.range (j - 1), (-1) ^ m' * ∑ S : Finset (Fin m), (sg S : R) *
            ∑ μ, (∑ b', P j μ b' * G S.card dd.1
              (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) (m', b')) *
              G (Sᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Sᶜ.orderEmbOfFin rfl i)))
                (q, b)) +
      2 * ∑ b', P 1 b b' * G m d w k (q, b') -
      if d = 0 then ∑ r : Fin m, (if m = 1 then (if k r = 0 ∧ q = 0 then P 0 b (w r) else 0) else 0)
        else 0)
    (p : ℕ → I → I → T) (hp : ∀ j a b, p j a b = ((-1 : ℤ) ^ (j + 1)) • Φ (P j a b))
    (C : ∀ n, (Fin n → I) → (Fin n → ℕ) → ℕ × I → T)
    (hC : ∀ n, n ≤ L + 1 → ∀ w k o, C n w k o = ∑ d ∈ Dn, Q d * Φ (G n d w k o)) :
    D (C m w k (q, b)) =
      -(∑ l : Fin B × I, (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • ∑ b', p l.1 l.2 b' * Φ (e b')) *
        C (m + 1) (Fin.cons (α := fun _ => I) l.2 w) (Fin.cons (α := fun _ => ℕ) l.1 k) (q, b)) +
      (∑ r, ∑ a : Fin B × I, (if k r ≤ a.1 + 1 then
        ((-1 : ℤ) ^ ((a.1 : ℕ) + k r)) • p (a.1 + 1 - k r) a.2 (w r) else 0) *
          C m (Function.update w r a.2) (Function.update k r a.1) (q, b)) +
      (∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ,
        (if q = 0 ∧ i.1 = 0 then 0 else -p i.1 b i.2) * C m w k (q + i.1 - 1, i.2)) -
      (∑ S : Finset (Fin m), sg S •
          ∑ l : Fin B × I, (∑ x ∈ Finset.range N ×ˢ Finset.univ,
            (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • p (l.1 + 2 + x.1) l.2 x.2) *
              C S.card (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) x) *
            C (Sᶜ.card + 1)
              (Fin.cons (α := fun _ => I) l.2 fun i => w (Sᶜ.orderEmbOfFin rfl i))
              (Fin.cons (α := fun _ => ℕ) l.1 fun i => k (Sᶜ.orderEmbOfFin rfl i)) (q, b)) +
      ∑ r : Fin m, if m = 1 then (if k r = 0 ∧ q = 0 then -p 0 b (w r) else 0) else 0 := by
  have hc1 : ∀ S : Finset (Fin m), S.card ≤ L + 1 := fun S => by
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  have hc2 : ∀ S : Finset (Fin m), Sᶜ.card + 1 ≤ L + 1 := fun S => by
    have := Sᶜ.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  have hpeN : ∀ j a, N < j → Φ (pe j a) = 0 := fun j a hj => by
    rw [hpe, map_sum]
    exact Finset.sum_eq_zero fun b' _ => by rw [map_mul, hPN j a b' hj, zero_mul]
  -- pulling constants out of the sum over the classes
  have pull : ∀ (s : Finset I) (c : I → R) (g : Γ → I → R),
      ∑ d ∈ Dn, Q d * Φ (∑ x ∈ s, c x * g d x) = ∑ x ∈ s, Φ (c x) * ∑ d ∈ Dn, Q d * Φ (g d x) := by
    intro s c g
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, ← mul_assoc, hΦc]
  have hsq : ∀ (i : ℕ) (x : T), ((-1 : ℤ) ^ i) • ((-1 : ℤ) ^ i) • x = x := fun i x => by
    rw [smul_smul, ← mul_pow]
    simp
  -- the derivative of one summand, with the sum over the Bernoulli index cut at `N`
  let X₁ : Γ → ℕ → R := fun d j => ∑ μ, pe j μ * G (m + 1) d (Fin.cons (α := fun _ => I) μ w)
            (Fin.cons (α := fun _ => ℕ) j k) (q, b)
  let X₂ : Γ → ℕ → R := fun d j => ∑ r, if 1 ≤ k r + j then ∑ μ, P j μ (w r) *
    G m d (Function.update w r μ) (Function.update k r (k r + j - 1)) (q, b) else 0
  let X₃ : Γ → ℕ → R := fun d j =>
    if 1 ≤ q + j then ∑ b', P j b b' * G m d w k (q + j - 1, b') else 0
  let X₄ : Γ → ℕ → R := fun d j => ∑ dd ∈ sp d, ∑ m' ∈ Finset.range (j - 1), (-1) ^ m' *
    ∑ S : Finset (Fin m), (sg S : R) * ∑ μ, (∑ b', P j μ b' * G S.card dd.1
              (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) (m', b')) *
              G (Sᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Sᶜ.orderEmbOfFin rfl i)))
                (q, b)
  let Y : Γ → R := fun d => ∑ b', P 1 b b' * G m d w k (q, b')
  let U : R := ∑ r : Fin m, (if m = 1 then (if k r = 0 ∧ q = 0 then P 0 b (w r) else 0) else 0)
  have z₁ : ∀ d j, N < j → Φ (X₁ d j) = 0 := fun d j hj => by
    simp only [X₁, map_sum, map_mul, hpeN j _ hj, zero_mul, Finset.sum_const_zero]
  have z₂ : ∀ d j, N < j → Φ (X₂ d j) = 0 := fun d j hj => by
    simp only [X₂, map_sum, apply_ite Φ, map_mul, hPN j _ _ hj, zero_mul, Finset.sum_const_zero,
      map_zero, ite_self]
  have z₃ : ∀ d j, N < j → Φ (X₃ d j) = 0 := fun d j hj => by
    simp only [X₃, map_sum, apply_ite Φ, map_mul, hPN j _ _ hj, zero_mul, Finset.sum_const_zero,
      map_zero, ite_self]
  have z₄ : ∀ d j, N < j → Φ (X₄ d j) = 0 := fun d j hj => by
    simp only [X₄, map_sum, map_mul, hPN j _ _ hj, zero_mul, Finset.sum_const_zero, mul_zero]
  have hd : ∀ d ∈ Dn, D (Q d * Φ (G m d w k (q, b))) =
      Q d * (-(∑ j ∈ Finset.range (N + 1),
        (Φ (X₁ d j) - Φ (X₂ d j) - Φ (X₃ d j) + Φ (X₄ d j)) + 2 * Φ (Y d) -
          if d = 0 then Φ U else 0)) := by
    intro d hdn
    rw [hQD, hδ]
    obtain ⟨N₀, hN₀⟩ := hG d hdn
    have h1 : δ (G m d w k (q, b)) = ∑ j ∈ Finset.range (max N₀ (N + 1)),
        (X₁ d j - X₂ d j - X₃ d j + X₄ d j) + 2 * Y d - if d = 0 then U else 0 :=
      hN₀ _ (le_max_left _ _)
    have h2 : ∑ j ∈ Finset.range (max N₀ (N + 1)),
        (Φ (X₁ d j) - Φ (X₂ d j) - Φ (X₃ d j) + Φ (X₄ d j)) = ∑ j ∈ Finset.range (N + 1),
        (Φ (X₁ d j) - Φ (X₂ d j) - Φ (X₃ d j) + Φ (X₄ d j)) := by
      have hv : ∀ j, N + 1 ≤ j → Φ (X₁ d j) - Φ (X₂ d j) - Φ (X₃ d j) + Φ (X₄ d j) = 0 :=
        fun j hj => by rw [z₁ d j hj, z₂ d j hj, z₃ d j hj, z₄ d j hj]; simp
      exact sum_range_eq_of_vanish _ (fun j hj => hv j (le_trans (le_max_right _ _) hj)) hv
    rw [h1, map_sub, map_add, map_sum, map_mul, map_ofNat, apply_ite Φ, map_zero, ← h2]
    simp only [map_add, map_sub]
  -- the four sums
  have t₁ : ∑ d ∈ Dn, Q d * ∑ j ∈ Finset.range (N + 1), Φ (X₁ d j) =
      ∑ l : Fin B × I, (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • ∑ b', p l.1 l.2 b' * Φ (e b')) *
        C (m + 1) (Fin.cons (α := fun _ => I) l.2 w) (Fin.cons (α := fun _ => ℕ) l.1 k) (q, b) := by
    have h1 : ∀ j, ∑ d ∈ Dn, Q d * Φ (X₁ d j) = ∑ μ, Φ (pe j μ) *
        C (m + 1) (Fin.cons (α := fun _ => I) μ w) (Fin.cons (α := fun _ => ℕ) j k) (q, b) := by
      intro j
      simp only [X₁, pull, hC (m + 1) (by omega)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j,
      sum_range_eq_of_vanish (b := B) _ (fun j hj => ?_) (fun j hj => ?_),
      ← Fin.sum_univ_eq_sum_range (fun j => ∑ μ, Φ (pe j μ) *
        C (m + 1) (Fin.cons (α := fun _ => I) μ w) (Fin.cons (α := fun _ => ℕ) j k) (q, b)) B,
      Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      rw [hpe, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [hp, map_mul, smul_mul_assoc, hsq]
    · exact Finset.sum_eq_zero fun μ _ => by rw [hpeN j μ hj, zero_mul]
    · refine Finset.sum_eq_zero fun μ _ => ?_
      rw [hC (m + 1) (by omega), Finset.sum_eq_zero, mul_zero]
      intro d hdn
      rw [hGB (m + 1) (by omega) d hdn _ _ _ 0 (by simpa using hj), map_zero, mul_zero]
  have t₂ : ∑ d ∈ Dn, Q d * ∑ j ∈ Finset.range (N + 1), Φ (X₂ d j) =
      ∑ r, ∑ a : Fin B × I, (if k r ≤ a.1 + 1 then
        ((-1 : ℤ) ^ ((a.1 : ℕ) + k r)) • p (a.1 + 1 - k r) a.2 (w r) else 0) *
          C m (Function.update w r a.2) (Function.update k r a.1) (q, b) := by
    let g : Fin m → ℕ → ℕ → T := fun r j a => ∑ μ, Φ (P j μ (w r)) *
      C m (Function.update w r μ) (Function.update k r a) (q, b)
    have h1 : ∀ j, ∑ d ∈ Dn, Q d * Φ (X₂ d j) =
        ∑ r, if 1 ≤ k r + j then g r j (k r + j - 1) else 0 := by
      intro j
      simp only [X₂, map_sum (g := Φ) (s := (Finset.univ : Finset (Fin m))), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · simp only [g, pull, hC m (by omega)]
      · simp
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_shift_modes (B := B) (k r) (g r) (fun j a hj => ?_) (fun j a ha => ?_),
      Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : k r ≤ (a : ℕ) + 1
      · simp only [ha, ↓reduceIte, g]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hp, smul_smul, ← pow_add,
          show (a : ℕ) + k r + (a + 1 - k r + 1) = (a + 1) + (a + 1) by omega, pow_add, ← mul_pow]
        simp
      · simp only [ha, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · exact Finset.sum_eq_zero fun μ _ => by rw [hPN j _ _ hj, zero_mul]
    · refine Finset.sum_eq_zero fun μ _ => ?_
      rw [hC m (by omega), Finset.sum_eq_zero, mul_zero]
      intro d hdn
      rw [hGB m (by omega) d hdn _ _ _ r (by simpa using ha), map_zero, mul_zero]
  have t₃ : ∑ d ∈ Dn, Q d * ∑ j ∈ Finset.range (N + 1), Φ (X₃ d j) -
      2 * ∑ d ∈ Dn, Q d * Φ (Y d) =
      ∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ,
        (if q = 0 ∧ i.1 = 0 then 0 else -p i.1 b i.2) * C m w k (q + i.1 - 1, i.2) := by
    have h1 : ∀ j, ∑ d ∈ Dn, Q d * Φ (X₃ d j) =
        if 1 ≤ q + j then ∑ b', Φ (P j b b') * C m w k (q + j - 1, b') else 0 := by
      intro j
      simp only [X₃]
      split_ifs
      · simp only [pull, hC m (by omega)]
      · simp
    have h2 : ∑ d ∈ Dn, Q d * Φ (Y d) = ∑ j ∈ Finset.range (N + 1),
        if j = 1 then ∑ b', Φ (P 1 b b') * C m w k (q, b') else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range (N + 1)) 1,
        ite_eq_left (Finset.mem_range.mpr (by omega))]
      simp only [Y, pull, hC m (by omega)]
    simp only [Finset.mul_sum (s := Finset.range (N + 1))]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j, h2, Finset.sum_product,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : q = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp
    · have h3 : 1 ≤ q + j := by omega
      simp only [h0, h3, ↓reduceIte]
      by_cases hj1 : j = 1
      · subst hj1
        simp only [↓reduceIte, hp, Nat.add_sub_cancel, two_mul, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [show ((-1 : ℤ) ^ (1 + 1)) = 1 by norm_num, one_smul, neg_mul]
        abel
      · simp only [hj1, ↓reduceIte, mul_zero, sub_zero]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [hp]
        rcases Nat.even_or_odd j with he | ho
        · rw [pow_succ, he.neg_one_pow]
          simp
        · rw [hPodd j b b' ho hj1]
          simp
  have t₄ : ∑ d ∈ Dn, Q d * ∑ j ∈ Finset.range (N + 1), Φ (X₄ d j) =
      ∑ S : Finset (Fin m), sg S •
          ∑ l : Fin B × I, (∑ x ∈ Finset.range N ×ˢ Finset.univ,
            (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • p (l.1 + 2 + x.1) l.2 x.2) *
              C S.card (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) x) *
            C (Sᶜ.card + 1)
              (Fin.cons (α := fun _ => I) l.2 fun i => w (Sᶜ.orderEmbOfFin rfl i))
              (Fin.cons (α := fun _ => ℕ) l.1 fun i => k (Sᶜ.orderEmbOfFin rfl i)) (q, b) := by
    -- the contribution of a splitting of the marks, a class at the node and two powers of `ψ`
    let g : Finset (Fin m) → ℕ → ℕ → T := fun S j m' => ∑ μ, ((-1 : ℤ) ^ m') •
      ((∑ b', Φ (P j μ b') * C S.card (fun i => w (S.orderEmbOfFin rfl i))
          (fun i => k (S.orderEmbOfFin rfl i)) (m', b')) *
        C (Sᶜ.card + 1) (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i)))
          (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Sᶜ.orderEmbOfFin rfl i))) (q, b))
    have h1 : ∀ j, ∑ d ∈ Dn, Q d * Φ (X₄ d j) =
        ∑ m' ∈ Finset.range (j - 1), ∑ S : Finset (Fin m), sg S • g S j m' := by
      intro j
      have h2 : ∀ d, Φ (X₄ d j) = ∑ m' ∈ Finset.range (j - 1), ∑ S : Finset (Fin m), sg S •
          ∑ μ, ((-1 : ℤ) ^ m') • ∑ dd ∈ sp d, (∑ b', Φ (P j μ b') * Φ (G S.card dd.1
              (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) (m', b'))) *
              Φ (G (Sᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Sᶜ.orderEmbOfFin rfl i)))
                (q, b)) := by
        intro d
        simp only [X₄, map_sum, map_mul, map_pow, map_neg, map_one, map_intCast]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        simp only [Finset.mul_sum (s := (Finset.univ : Finset (Finset (Fin m))))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Finset.mul_sum (s := (Finset.univ : Finset I)) (a := (sg S : T)),
          Finset.mul_sum (s := (Finset.univ : Finset I)) (a := ((-1 : T) ^ m')),
          Finset.smul_sum (s := (Finset.univ : Finset I))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun dd _ => ?_
        rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc,
          ← (Int.cast_commute (sg S) ((-1 : T) ^ m')).eq]
        simp only [mul_assoc]
      simp only [h2, Finset.mul_sum (s := Finset.range (j - 1)),
        Finset.mul_sum (s := (Finset.univ : Finset (Finset (Fin m))))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [mul_smul_comm]
      rw [← Finset.smul_sum]
      congr 1
      simp only [Finset.mul_sum (s := (Finset.univ : Finset I)), mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      rw [sum_splittings_mul Dn hDn Q hQ hQm hQc sp hsp (fun d => ∑ b', Φ (P j μ b') *
        Φ (G S.card d (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i))
          (m', b'))) (fun d => Φ (G (Sᶜ.card + 1) d
                (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Sᶜ.orderEmbOfFin rfl i)))
                (q, b))), ← hC _ (hc2 S)]
      congr 1
      have h3 := pull (Finset.univ : Finset I) (fun b' => P j μ b') fun d b' =>
        G S.card d (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) (m', b')
      simp only [map_sum, map_mul] at h3
      rw [h3]
      simp only [hC _ (hc1 S)]
    simp only [Finset.mul_sum (s := Finset.range (N + 1))]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j,
      Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [← Finset.smul_sum]
    congr 1
    rw [sum_node_modes (B := B) (g S) (fun j m' hj => ?_) (fun j m' hj => ?_),
      Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [g]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (a : ℕ) + 2 + x - 2 - x = a by omega, ← smul_mul_assoc, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [hp, smul_smul, ← pow_add, smul_mul_assoc]
      congr 1
      rw [show (a : ℕ) + 1 + (a + 2 + x + 1) = (a + 2) + (a + 2) + x by omega, pow_add, pow_add,
        ← mul_pow]
      simp
    · exact Finset.sum_eq_zero fun μ _ => by simp [hPN j _ _ hj]
    · refine Finset.sum_eq_zero fun μ _ => ?_
      rw [hC _ (hc2 S), Finset.sum_eq_zero (s := Dn), mul_zero, smul_zero]
      intro d hdn
      rw [hGB _ (hc2 S) d hdn _ _ _ 0 (by simpa using hj), map_zero, mul_zero]
  have t₅ : ∑ d ∈ Dn, Q d * (if d = 0 then Φ U else 0) =
      ∑ r : Fin m, if m = 1 then (if k r = 0 ∧ q = 0 then -p 0 b (w r) else 0) else 0 := by
    rw [Finset.sum_eq_single 0 (fun d _ hd0 => by simp [hd0]) (fun h => absurd h0 h), hQ0, one_mul,
      ite_eq_left rfl]
    simp only [U, map_sum, apply_ite Φ, map_zero, hp]
    simp
  rw [hC m (by omega), map_sum, Finset.sum_congr rfl hd, ← t₁, ← t₂, ← t₃, ← t₄, ← t₅]
  have h2c : ∀ d x, Q d * (2 * x) = 2 * (Q d * x) := fun d x => by
    rw [two_mul, two_mul, mul_add]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_neg, mul_add, mul_sub, h2c,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  abel

end HodgeAtoms.QRR
