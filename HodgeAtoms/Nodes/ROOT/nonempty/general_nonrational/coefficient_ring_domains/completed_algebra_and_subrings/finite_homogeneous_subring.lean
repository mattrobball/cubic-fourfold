module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.MvPowerSeries.Basic

public section

open scoped Classical

/-- Finite sums of weighted homogeneous polynomial-coefficient Novikov series form a
subring contained in the polynomial-coefficient subring. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.completed_algebra_and_subrings.finite_homogeneous_subring"]
theorem finite_homogeneous_subring
    (M : Type*) [AddCommMonoid M] (V : Type*) [Fintype V] (K : Type*) [CommRing K]
    (e : M →+ ℝ)
    (g : M →+ ℤ) (w : V → ℤ) :
    let B := TauCeti.NovikovSeries (MvPowerSeries V K) M e
    let iota : MvPolynomial V K →+* MvPowerSeries V K :=
      MvPolynomial.coeToMvPowerSeries.ringHom
    let C : B → Prop := fun a => ∀ β : M, a.coeff β ∈ iota.range
    let homogeneous : B → ℤ → Prop := fun a k =>
      C a ∧ ∀ β : M, ∀ I : V →₀ ℕ,
        MvPowerSeries.coeff I (a.coeff β) ≠ 0 →
        g β + I.sum (fun v n => (n : ℤ) * w v) = k
    let R : B → Prop := fun a =>
      ∃ (n : ℕ) (a_ : Fin n → B) (k_ : Fin n → ℤ),
        (∀ j, homogeneous (a_ j) (k_ j)) ∧ a = ∑ j, a_ j
    ∃ S : Subring B, (∀ a : B, (a ∈ S ↔ R a)) ∧ (∀ a : B, R a → C a) := by
  classical
  intro B iota C homogeneous R
  let Rng : Subring (MvPowerSeries V K) :=
    MvPolynomial.coeToMvPowerSeries.ringHom.range
  -- Step 1: zero is homogeneous of weight 0
  have hzero_hom : homogeneous 0 0 := by
    constructor
    · intro β
      rw [TauCeti.NovikovSeries.coeff_zero]
      exact Rng.zero_mem
    · intro β I hne
      change MvPowerSeries.coeff I ((0 : B).coeff β) ≠ 0 at hne
      rw [TauCeti.NovikovSeries.coeff_zero] at hne
      exact False.elim (hne (by simp))
  -- Step 2: one is homogeneous of weight 0
  have hone_hom : homogeneous 1 0 := by
    constructor
    · intro β
      show (1 : B).coeff β ∈ iota.range
      rw [TauCeti.NovikovSeries.coeff_one]
      by_cases hβ : β = 0
      · simp only [hβ, ite_true]
        exact Rng.one_mem
      · simp only [hβ, ite_false]
        exact Rng.zero_mem
    · intro β I hne
      change MvPowerSeries.coeff I ((1 : B).coeff β) ≠ 0 at hne
      rw [TauCeti.NovikovSeries.coeff_one] at hne
      by_cases hβ : β = 0
      · rw [ite_eq_left] at hne
        · -- coeff I 1 ≠ 0 implies I = 0
          have hI0 : I = 0 := by
            by_contra hne0
            have hcoeff : MvPowerSeries.coeff I (1 : MvPowerSeries V K) = 0 := by
              rw [MvPowerSeries.coeff_one]
              simp [hne0]
            exact hne hcoeff
          rw [hI0]
          rw [hβ, map_zero]
          simp
        · exact hβ
      · rw [ite_eq_right] at hne
        · rw [map_zero] at hne
          exact absurd rfl hne
        · exact hβ
  -- Step 3: neg preserves homogeneity
  have hneg_hom : ∀ (a : B) (k : ℤ), homogeneous a k → homogeneous (-a) k := by
    intro a k ha
    constructor
    · intro β
      show (-a).coeff β ∈ iota.range
      have h : (-a).coeff β = -(a.coeff β) := rfl
      rw [h]
      exact Rng.neg_mem (ha.1 β)
    · intro β I hne
      have h : MvPowerSeries.coeff I ((-a).coeff β) =
          -MvPowerSeries.coeff I (a.coeff β) := by
        have h2 : ((-a).coeff β) = -(a.coeff β) := rfl
        rw [h2, map_neg]
      rw [h] at hne
      have ha_nz : MvPowerSeries.coeff I (a.coeff β) ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      exact ha.2 β I ha_nz
  -- Step 4: product preserves homogeneity (the hard part)
  -- For C: use that polynomial range is a subring closed under finite sums/products
  -- For weight: use the Novikov convolution + MvPowerSeries.coeff_mul antidiagonal
  have hmul_hom : ∀ (a b : B) (k1 k2 : ℤ),
      homogeneous a k1 → homogeneous b k2 → homogeneous (a * b) (k1 + k2) := by
    intro a b k1 k2 ha hb
    constructor
    · -- C (a * b): coefficients are polynomial
      intro β
      show (a * b).coeff β ∈ iota.range
      rw [TauCeti.NovikovSeries.coeff_mul]
      exact Rng.sum_mem fun p _ => Rng.mul_mem (ha.1 p.1) (hb.1 p.2)
    · intro β I hne
      rw [TauCeti.NovikovSeries.coeff_mul, map_sum] at hne
      obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hcond : p.1 + p.2 = β := ((Set.Finite.mem_toFinset _).mp hp).1
      -- hterm : coeff I (a.coeff p.1 * b.coeff p.2) ≠ 0
      rw [MvPowerSeries.coeff_mul] at hterm
      -- hterm : ∑_{J+K=I} coeff J (a.coeff p.1) * coeff K (b.coeff p.2) ≠ 0
      have hex2 : ∃ q ∈ Finset.antidiagonal I,
          MvPowerSeries.coeff q.1 (a.coeff p.1) *
            MvPowerSeries.coeff q.2 (b.coeff p.2) ≠ 0 := by
        by_contra hn
        apply hterm
        apply Finset.sum_eq_zero
        intro q hq
        by_contra hqn
        exact hn ⟨q, hq, hqn⟩
      rcases hex2 with ⟨q, hq, hprod⟩
      have hJ : MvPowerSeries.coeff q.1 (a.coeff p.1) ≠ 0 := by
        intro h0
        apply hprod
        simp [h0]
      have hK : MvPowerSeries.coeff q.2 (b.coeff p.2) ≠ 0 := by
        intro h0
        apply hprod
        simp [h0]
      -- Apply homogeneity hypotheses
      have h1 := ha.2 p.1 q.1 hJ
      have h2 := hb.2 p.2 q.2 hK
      -- h1 : g p.1 + q.1.sum (fun v n => (n:ℤ) * w v) = k1
      -- h2 : g p.2 + q.2.sum (fun v n => (n:ℤ) * w v) = k2
      have hJK : q.1 + q.2 = I := Finset.mem_antidiagonal.mp hq
      -- Weighted sum additivity: I.sum = q.1.sum + q.2.sum
      have hsum : I.sum (fun v n => (n : ℤ) * w v) =
          q.1.sum (fun v n => (n : ℤ) * w v) + q.2.sum (fun v n => (n : ℤ) * w v) := by
        rw [← hJK]
        rw [Finsupp.sum_add_index]
        · intro v
          simp
        · intro v b1 b2
          simp [Nat.cast_add, add_mul]
      -- g is a monoid hom: g β = g p.1 + g p.2
      have hg : g β = g p.1 + g p.2 := by
        rw [← hcond, map_add]
      -- Combine
      rw [hg, hsum]
      calc (g p.1 + g p.2) + (q.1.sum (fun v n => (n : ℤ) * w v) + q.2.sum (fun v n => (n : ℤ) * w v))
          = (g p.1 + q.1.sum (fun v n => (n : ℤ) * w v)) + (g p.2 + q.2.sum (fun v n => (n : ℤ) * w v)) := by
            ring
        _ = k1 + k2 := by rw [h1, h2]
  -- Step 5: R is closed under zero, one, add, neg, mul
  have hR_zero : R 0 := by
    refine ⟨1, fun _ => 0, fun _ => 0, fun _ => hzero_hom, ?_⟩
    simp
  have hR_one : R 1 := by
    refine ⟨1, fun _ => 1, fun _ => 0, fun _ => hone_hom, ?_⟩
    simp
  have hR_neg : ∀ a : B, R a → R (-a) := by
    intro a ha
    rcases ha with ⟨n, a_, k_, hhom, rfl⟩
    refine ⟨n, fun j => -(a_ j), k_, fun j => hneg_hom _ _ (hhom j), ?_⟩
    simp [Finset.sum_neg_distrib]
  have hR_add : ∀ a b : B, R a → R b → R (a + b) := by
    intro a b ha hb
    rcases ha with ⟨n1, a1, k1, h1, rfl⟩
    rcases hb with ⟨n2, a2, k2, h2, rfl⟩
    -- Use Fin (n1 + n2) ≃ Fin n1 ⊕ Fin n2
    let f : Fin (n1 + n2) → B := fun j => (finSumFinEquiv.symm j).elim a1 a2
    let kf : Fin (n1 + n2) → ℤ := fun j => (finSumFinEquiv.symm j).elim k1 k2
    refine ⟨n1 + n2, f, kf, ?_, ?_⟩
    · intro j
      rcases hj : finSumFinEquiv.symm j with _ | _
      · simp [f, kf, hj]
        exact h1 _
      · simp [f, kf, hj]
        exact h2 _
    · -- ∑_{j : Fin (n1+n2)} f j = ∑_{i} a1 i + ∑_{j} a2 j
      have h1 : ∑ j : Fin (n1 + n2), f j = ∑ k : Fin n1 ⊕ Fin n2, k.elim a1 a2 :=
        Equiv.sum_comp finSumFinEquiv.symm _
      rw [h1, Fintype.sum_sum_type]
      simp [Sum.elim]
  have hR_mul : ∀ a b : B, R a → R b → R (a * b) := by
    intro a b ha hb
    rcases ha with ⟨n1, a1, k1, h1, rfl⟩
    rcases hb with ⟨n2, a2, k2, h2, rfl⟩
    -- Use Fin (n1 * n2) ≃ Fin n1 × Fin n2
    let f : Fin (n1 * n2) → B := fun p => a1 (finProdFinEquiv.symm p).1 * a2 (finProdFinEquiv.symm p).2
    let kf : Fin (n1 * n2) → ℤ := fun p => k1 (finProdFinEquiv.symm p).1 + k2 (finProdFinEquiv.symm p).2
    refine ⟨n1 * n2, f, kf, ?_, ?_⟩
    · intro p
      simp [f, kf]
      exact hmul_hom _ _ _ _ (h1 _) (h2 _)
    · -- ∑_{p : Fin (n1*n2)} f p = (∑_{i} a1 i) * (∑_{j} a2 j)
      have h1 : ∑ p : Fin (n1 * n2), f p = ∑ q : Fin n1 × Fin n2, a1 q.1 * a2 q.2 := by
        have h := Equiv.sum_comp finProdFinEquiv.symm (fun q : Fin n1 × Fin n2 => a1 q.1 * a2 q.2)
        convert h using 2
      rw [h1, Finset.sum_mul_sum, Fintype.sum_prod_type]
  -- Step 6: Build the Subring
  let S : Subring B := {
    carrier := {a | R a},
    zero_mem' := hR_zero,
    one_mem' := hR_one,
    add_mem' := fun ha hb => hR_add _ _ ha hb,
    neg_mem' := fun ha => hR_neg _ ha,
    mul_mem' := fun ha hb => hR_mul _ _ ha hb
  }
  refine ⟨S, ?_, ?_⟩
  · intro a
    rfl
  · intro a ha
    rcases ha with ⟨n, a_, k_, hhom, rfl⟩
    intro β
    rw [TauCeti.NovikovSeries.coeff_sum]
    apply Rng.sum_mem
    intro j _
    exact (hhom j).1 β
