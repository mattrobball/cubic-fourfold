module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.numeric_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrExponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_untwisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.operator_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.poly_order
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_2

public section

open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

theorem cast_eq_of_odd_iff {a b : ℕ} (h : Odd a ↔ Odd b) :
    (((a : ℕ) : ℤ) : ZMod 2) = (((b : ℕ) : ℤ) : ZMod 2) := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).mpr ?_
  rw [Nat.odd_iff, Nat.odd_iff] at h
  change (a : ℤ) % 2 = (b : ℤ) % 2
  omega

section Small

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H] {I : Type} (φ : Module.Basis I ℂ H)

/-- The matrices of the exponent of the operator are small. -/
theorem aeval_flowMatrix_mem (n D : ℕ) {A : Type} [Fintype A] (weight : A → ℤ) (ch : A → ℕ → H)
    (j : ℕ) (a b : I) :
    Polynomial.aeval (stageLambda (Γ := Γ) ω degx pos n 1)
      (flowMatrix φ D ch (fun α => twistParameter (weight α)) j a b) ∈ stageSmall ω degx pos n := by
  rw [aeval_flowMatrix]
  refine AddSubgroup.sum_mem _ fun z _ => ?_
  by_cases hz : z.1 + j - 1 = 0
  · have h : twistParameter (weight z.2) (z.1 + j - 1) = 0 := by rw [hz]; simp [twistParameter]
    rw [h, zero_mul, zero_div, zero_mul, zero_smul]
    exact zero_mem _
  · exact stageSmall_smul ω degx pos n _ _ (stageLambda_mem_stageSmall ω degx pos n _ hz)

theorem monomial_eq_zero_of_energy (n : ℕ) (d : Γ) (hd : (n : ℝ) + 1 ≤ ω d) :
    Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨d, by exact_mod_cast hd, rfl⟩)))

end Small

variable {Γ J : Type} [AddCommMonoid Γ] [DecidableEq Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) {H : Type} [Ring H] [Algebra ℂ H]
  {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ H) (deg : I → ℕ)

/-- Untwisting of the J-function on a stage: if the output series of `corr₁` and `corr₀` are the
values at `u = 1` and `u = 0` of numerical correlators satisfying the flow equation, then the
inverse of the operator sends the J-function of `corr₁` at `t` to that of `corr₀` at `t'`, as soon as
the nonnegative modes agree. -/
theorem jStage_untwisting (hΓ : ∀ d, Even (degΓ d)) (hω : ∀ d e, ω (d + e) = ω d + ω e)
    (hω0 : ∀ d, 0 ≤ ω d) (n : ℕ) (hP : IsSuperParity (stageParity degΓ ω degx pos n))
    (corr₁ corr₀ : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (hcp₁ : ∀ m d (w : Fin m → I) k, Odd (∑ i, deg (w i)) → corr₁ m d (fun i => φ (w i)) k = 0)
    (hcp₀ : ∀ m d (w : Fin m → I) k, Odd (∑ i, deg (w i)) → corr₀ m d (fun i => φ (w i)) k = 0)
    (hc2₁ : ∀ m a k, m ≤ 2 → corr₁ m 0 a k = 0) (hc2₀ : ∀ m a k, m ≤ 2 → corr₀ m 0 a k = 0)
    (φd : I → H) (N₁ N₀ : ℕ) (c₁ c₀ : ℕ → H)
    (Dn : Finset Γ) (hDn : ∀ d, d ∈ Dn ↔ ω d < (n : ℝ) + 1)
    (sp : Γ → Finset (Γ × Γ)) (hsp : ∀ d x, x ∈ sp d ↔ x.1 + x.2 = d)
    (B : ℕ) (hB : 0 < B)
    (hcB₁ : ∀ m, m ≤ 3 * (n + 1) → ∀ d ∈ Dn, ∀ a k, B ≤ ∑ i, k i → corr₁ (m + 1) d a k = 0)
    (hcB₀ : ∀ m, m ≤ 3 * (n + 1) → ∀ d ∈ Dn, ∀ a k, B ≤ ∑ i, k i → corr₀ (m + 1) d a k = 0)
    (D : ℕ) {A : Type} [Fintype A] (weight : A → ℤ) (ch : A → ℕ → H)
    (hD : ∀ α l, D < l → ch α l = 0)
    (hchp : ∀ α l a b, φ.repr (ch α l * φ b) a ≠ 0 → (Odd (deg a) ↔ Odd (deg b)))
    (hep : ∀ b, φ.repr 1 b ≠ 0 → ¬ Odd (deg b))
    (P : ℕ → I → I → Polynomial ℂ)
    (hPdef : P = flowMatrix φ D ch (fun α => twistParameter (weight α)))
    (G : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → ℕ × I → Polynomial (Polynomial ℂ))
    (hGs : ∀ n d (w : Fin n → I) (k : Fin n → ℕ) o (σ : Equiv.Perm (Fin n)),
      G n d (w ∘ σ) (k ∘ σ) o = bulkKoszulSign (fun i => (deg (w i) : ℤ)) σ • G n d w k o)
    (hGp : ∀ n d (w : Fin n → I) (k : Fin n → ℕ) (o : ℕ × I), G n d w k o ≠ 0 →
      (Odd (oddCount fun i => (deg (w i) : ℤ)) ↔ Odd ((deg o.2 : ℕ) : ℤ)))
    (hGB : ∀ m, m ≤ 3 * (n + 1) + 1 → ∀ d ∈ Dn, ∀ w k o r, B ≤ k r + 1 → G m d w k o = 0)
    (hG1 : ∀ m d w k q b, (G m d w k (q, b)).eval 1 = ∑ e, (-1) ^ deg e *
      ((∑ j ∈ Finset.range (N₁ + 1), Polynomial.monomial j (φ.repr (c₁ j * φd e) b)) *
        corr₁ (m + 1) d (fun j => φ ((Fin.snoc (α := fun _ => I) w e : Fin (m + 1) → I) j))
          (Fin.snoc (α := fun _ => ℕ) k q)))
    (hG0 : ∀ m d w k q b, (G m d w k (q, b)).eval 0 = ∑ e, (-1) ^ deg e *
      ((∑ j ∈ Finset.range (N₀ + 1), Polynomial.monomial j (φ.repr (c₀ j * φd e) b)) *
        corr₀ (m + 1) d (fun j => φ ((Fin.snoc (α := fun _ => I) w e : Fin (m + 1) → I) j))
          (Fin.snoc (α := fun _ => ℕ) k q)))
    (hG : ∀ m (w : Fin m → I) (k : Fin m → ℕ) (q : ℕ) (b : I) d, ∃ N₀, ∀ M, N₀ ≤ M →
      Polynomial.derivative (G m d w k (q, b)) =
      ∑ j ∈ Finset.range M,
        (∑ μ, (∑ b', Polynomial.C (P j μ b') * Polynomial.C (Polynomial.C (φ.repr 1 b'))) *
            G (m + 1) d (Fin.cons (α := fun _ => I) μ w)
            (Fin.cons (α := fun _ => ℕ) j k) (q, b) -
          (∑ r, if 1 ≤ k r + j then ∑ μ, Polynomial.C (P j μ (w r)) *
            G m d (Function.update w r μ) (Function.update k r (k r + j - 1)) (q, b) else 0) -
          (if 1 ≤ q + j then ∑ b', Polynomial.C (P j b b') * G m d w k (q + j - 1, b') else 0) +
          ∑ dd ∈ sp d, ∑ m' ∈ Finset.range (j - 1), (-1) ^ m' * ∑ Y : Finset (Fin m),
            (((-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) Y Yᶜ : ℤ) :
              Polynomial (Polynomial ℂ)) *
            ∑ μ, (∑ b', Polynomial.C (P j μ b') * G Y.card dd.1
              (fun i => w (Y.orderEmbOfFin rfl i)) (fun i => k (Y.orderEmbOfFin rfl i)) (m', b')) *
              G (Yᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Yᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Yᶜ.orderEmbOfFin rfl i)))
                (q, b)) +
      2 * ∑ b', Polynomial.C (P 1 b b') * G m d w k (q, b') -
      if d = 0 then ∑ r : Fin m, (if m = 1 then
        (if k r = 0 ∧ q = 0 then Polynomial.C (P 0 b (w r)) else 0) else 0) else 0)
    (t t' x y : LoopStage ω degx pos H n)
    (ht : ∀ k a, loopCoord ω degx pos φ n k a t ∈
      stageParity degΓ ω degx pos n ((deg a : ℤ) : ZMod 2))
    (ht' : ∀ k a, loopCoord ω degx pos φ n k a t' ∈
      stageParity degΓ ω degx pos n ((deg a : ℤ) : ZMod 2))
    (hts : ∀ (k : ℕ) a, loopCoord ω degx pos φ n (k : ℤ) a t ∈ stageSmall ω degx pos n)
    (hts' : ∀ (k : ℕ) a, loopCoord ω degx pos φ n (k : ℤ) a t' ∈ stageSmall ω degx pos n)
    (ht0 : ∀ (q : ℕ) b, loopCoord ω degx pos φ n (-(q : ℤ) - 1) b t = 0)
    (ht0' : ∀ (q : ℕ) b, loopCoord ω degx pos φ n (-(q : ℤ) - 1) b t' = 0)
    (hx : x = jStage degΓ ω degx pos corr₁ φ deg φd N₁ c₁ n t)
    (hxp : ∀ k a, loopCoord ω degx pos φ n k a x ∈
      stageParity degΓ ω degx pos n ((deg a : ℤ) : ZMod 2))
    (hy : y = ∑ r ∈ Finset.range (n + 1), ((-1) ^ r * (r.factorial : ℂ)⁻¹) •
      ((Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
        Module.End ℂ (LoopStage ω degx pos H n)) ^ r) x)
    (hty : ∀ (k : ℕ) a, loopCoord ω degx pos φ n (k : ℤ) a t' =
      loopCoord ω degx pos φ n (k : ℤ) a y -
        if k = 1 then algebraMap ℂ (Stage ω degx pos n) (φ.repr 1 a) else 0) :
    y = jStage degΓ ω degx pos corr₀ φ deg φd N₀ c₀ n t' := by
  have hDn' : ∀ d, d ∉ Dn →
      Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d) = 0 := fun d hd =>
    monomial_eq_zero_of_energy ω degx pos n d (not_lt.mp fun h => hd ((hDn d).mpr h))
  have h𝔫L := stageSmall_prod degx pos hω hω0 n
  obtain ⟨E, hE⟩ : ∃ E : Module.End ℂ (LoopStage ω degx pos H n), E =
    Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) := ⟨_, rfl⟩
  rw [← hE] at hy
  have hyc : ∀ k a, loopCoord ω degx pos φ n k a y = ∑ r ∈ Finset.range (n + 1),
      ((-1) ^ r * (r.factorial : ℂ)⁻¹) • loopCoord ω degx pos φ n k a ((E ^ r) x) := by
    intro k a
    rw [hy, map_sum]
    exact Finset.sum_congr rfl fun r _ => map_smul _ _ _
  have hxn : ∀ (k : ℕ) b, loopCoord ω degx pos φ n (k : ℤ) b x =
      loopCoord ω degx pos φ n (k : ℤ) b t +
        if k = 1 then algebraMap ℂ (Stage ω degx pos n) (φ.repr 1 b) else 0 := fun k b => by
    rw [hx]
    exact loopCoord_jStage_nonneg degΓ ω degx pos φ deg hΓ n hP corr₁ hcp₁ hc2₁ φd N₁ c₁ t ht
      (stageSmall ω degx pos n) _ h𝔫L hts Dn hDn' B hcB₁ k b
  refine loopCoord_ext ω degx pos φ n _ _ fun κ b => ?_
  by_cases hκ : 0 ≤ κ
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hκ
    rw [loopCoord_jStage_nonneg degΓ ω degx pos φ deg hΓ n hP corr₀ hcp₀ hc2₀ φd N₀ c₀ t' ht'
      (stageSmall ω degx pos n) _ h𝔫L hts' Dn hDn' B hcB₀ k b, hty, sub_add_cancel]
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, κ = -(q : ℤ) - 1 := ⟨(-κ - 1).toNat, by omega⟩
  rw [loopCoord_jStage_neg degΓ ω degx pos φ deg hΓ n hP corr₀ hcp₀ hc2₀ φd N₀ c₀ t' ht'
    (stageSmall ω degx pos n) _ h𝔫L hts' Dn hDn' B hcB₀ q b (ht0' q b), hyc]
  have hmain := stage_untwisting (S := Stage ω degx pos n) hP
    (fun a c x hx => stageParity_smul degΓ ω degx pos n a c x hx)
    (stageLambda ω degx pos n 1) (fun s => monomial_central ω degx pos n 1 0 s)
    (stageLambda_mem_stageParity degΓ ω degx pos hΓ n 1)
    Dn ((hDn 0).mpr (by
      have h : ω 0 = 0 := by simpa using hω 0 0
      rw [h]
      positivity))
    (fun a b h => by
      have h1 := (hDn _).mp h
      rw [hω] at h1
      exact ⟨(hDn a).mpr (by linarith [hω0 b]), (hDn b).mpr (by linarith [hω0 a])⟩)
    (fun d => Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d))
    (by rw [polyMonomial_zero_zero, map_one]) hDn'
    (fun a b => by rw [← map_mul, polyMonomial_mul])
    (fun d s => monomial_central ω degx pos n 0 d s) sp hsp
    (𝔫 := stageSmall ω degx pos n) (fun x y hx => stageSmall_mul ω degx pos n x y hx)
    (3 * (n + 1)) (by omega) h𝔫L (fun i => (deg i : ℤ)) (n + 1) (by omega) P
    (fun j a b hj => by rw [hPdef]; exact aeval_flowMatrix_eq_zero ω degx pos φ n D ch _ j a b hj)
    (fun j a b => by rw [hPdef]; exact aeval_flowMatrix_mem ω degx pos φ n D weight ch j a b)
    (fun j a b hj hj1 => by rw [hPdef]; exact flowMatrix_odd φ D ch _ j a b hj hj1)
    (fun j a b h => cast_eq_of_odd_iff
      (flowMatrix_ne_zero φ D ch (fun α => twistParameter (weight α)) deg hchp j a b
        (by rw [hPdef] at h; exact h)))
    (fun b => φ.repr 1 b)
    (fun b h => (cast_eq_of_odd_iff (a := deg b) (b := 0)
      (iff_of_false (hep b h) (by simp))).trans (by simp))
    G hGs hGp B hB hGB (fun m w k q b d _ => hG m w k q b d)
    (fun r k a => loopCoord ω degx pos φ n k a ((E ^ r) x))
    (fun r k a => by
      simp only [pow_succ', Module.End.mul_apply]
      conv_lhs => rw [hE]
      rw [loopCoord_qrrExponent ω degx pos φ n D weight ch hD, hPdef, ← hE]
      simp only [pow_succ]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm])
    (n + 1) (fun k a => by
      simp only [hE, lmul_qrrExponent_pow_eq_zero, LinearMap.zero_apply, map_zero])
    (fun k a => by
      simp only [pow_zero, Module.End.one_apply]
      exact hxp k a)
    (fun k a => by
      simp only [pow_zero, Module.End.one_apply]
      rw [hxn, add_sub_cancel_right]
      exact hts k a)
    (fun q b => by
      simp only [pow_zero, Module.End.one_apply, hxn, add_sub_cancel_right, hG1]
      rw [hx]
      exact loopCoord_jStage_neg degΓ ω degx pos φ deg hΓ n hP corr₁ hcp₁ hc2₁ φd N₁ c₁ t ht
        (stageSmall ω degx pos n) _ h𝔫L hts Dn hDn' B hcB₁ q b (ht0 q b)) q b
  refine hmain.trans ?_
  simp only [hG0, hty, hyc]

end HodgeAtoms.QRR
