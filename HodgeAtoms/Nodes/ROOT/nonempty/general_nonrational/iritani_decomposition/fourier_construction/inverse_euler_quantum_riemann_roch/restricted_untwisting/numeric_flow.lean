module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_flow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.numeric_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.three_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.basis_flow
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

section Setup

variable {H : Type*} [Ring H] [Algebra ℂ H] {I : Type*} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ H) (φd : I → H) (J : H →ₗ[ℂ] ℂ)
    (hδ : ∀ i j, J (φ j * φd i) = if j = i then 1 else 0) (deg : I → ℕ) (D : ℕ)
    (T : Polynomial H) (hT : T ^ (D + 1) = 0) (hTD : ∀ r i, D < i → (T ^ r).coeff i = 0)
    (hTc : ∀ r p x, (T ^ r).coeff p * x = x * (T ^ r).coeff p)
    {A : Type*} [Fintype A] (ch : A → ℕ → H) (tp : A → ℕ → ℂ)
    (hz : ∀ r q α l w e, (-1) ^ deg e * J ((T ^ r).coeff q * (ch α l * φ w) * φ e) =
      J (φ e * ((T ^ r).coeff q * (ch α l * φ w))))

include hδ hT hTD hTc hz in
/-- The insertion of the class of `ψ`-power zero in the three-point numbers of degree zero. -/
theorem three_point_flow (C₃ : (Fin 3 → ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 => H)
      (Polynomial (Polynomial ℂ)))
    (h30 : ∀ k a, C₃ k a = if k = 0 then
      ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
        lambdaConst ((r.factorial : ℂ)⁻¹ * J (a 0 * a 1 * a 2 * (T ^ r).coeff q)) q *
          Polynomial.X ^ r else 0) (w : Fin 1 → I) (b : I) :
    ∑ μ, (∑ b', Polynomial.C (flowMatrix φ D ch tp 0 μ b') *
        Polynomial.C (Polynomial.C (φ.repr 1 b'))) *
      ∑ e, (-1) ^ deg e * (dualOutput φ φd D T b e * C₃ 0 fun i => φ
        ((Fin.snoc (α := fun _ => I) (Fin.cons (α := fun _ => I) μ w) e : Fin 3 → I) i)) =
      Polynomial.C (flowMatrix φ D ch tp 0 b (w 0)) := by
  have hw : ∀ μ e, (fun i => φ ((Fin.snoc (α := fun _ => I) (Fin.cons (α := fun _ => I) μ w) e :
      Fin 3 → I) i)) = Fin.cons (α := fun _ => H) (φ μ) ![φ (w 0), φ e] := by
    intro μ e
    funext i
    fin_cases i <;> rfl
  have h1 : ∀ z : ℕ × A, ∀ e, ∑ μ, algebraMap ℂ (Polynomial (Polynomial ℂ))
      (φ.repr (ch z.2 z.1) μ) * C₃ 0 (Fin.cons (α := fun _ => H) (φ μ) ![φ (w 0), φ e]) =
      ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
        lambdaConst ((r.factorial : ℂ)⁻¹ * J (ch z.2 z.1 * φ (w 0) * φ e * (T ^ r).coeff q)) q *
          Polynomial.X ^ r := by
    intro z e
    rw [← multilinear_expand_cons φ (C₃ 0) ![φ (w 0), φ e] (ch z.2 z.1), h30, ite_eq_left rfl]
    rfl
  have h2 : ∀ z : ℕ × A, ∑ e, (-1) ^ deg e * (dualOutput φ φd D T b e *
      ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
        lambdaConst ((r.factorial : ℂ)⁻¹ * J (ch z.2 z.1 * φ (w 0) * φ e * (T ^ r).coeff q)) q *
          Polynomial.X ^ r) =
      algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr (ch z.2 z.1 * φ (w 0)) b) := fun z =>
    three_point_output φ φd J hδ deg D T hT hTD hTc (ch z.2 z.1 * φ (w 0))
      (fun r q e => hz r q z.2 z.1 (w 0) e) (dualOutput φ φd D T) (dualOutput_def φ φd D T) b
  simp only [hw, flowMatrix_unit]
  rw [C_flowMatrix]
  simp only [← h2, ← h1, Finset.sum_mul, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => Finset.sum_comm) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun μ _ => ?_
  ring

variable (hchc : ∀ α l x, ch α l * x = x * ch α l)
    (hchp : ∀ α l a b, φ.repr (ch α l * φ b) a ≠ 0 → (Odd (deg a) ↔ Odd (deg b)))
    (hTch : ∀ l, l ≤ D → T.coeff l = ∑ α, tp α l • ch α l)
    {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ] (sp : Γ → Finset (Γ × Γ))
    (hsp0 : ∀ x ∈ sp 0, x = (0, 0))
    (C : ∀ n : ℕ, Γ → (Fin n → ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H)
      (Polynomial (Polynomial ℂ)))
    (h02 : ∀ n k a, n ≤ 2 → C n 0 k a = 0)
    (h30 : ∀ k a, C 3 0 k a = if k = 0 then
      ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
        lambdaConst ((r.factorial : ℂ)⁻¹ * J (a 0 * a 1 * a 2 * (T ^ r).coeff q)) q *
          Polynomial.X ^ r else 0)
    (hflow : ∀ n d (w : Fin n → I) (k : Fin n → ℕ) (o : I) (q : ℕ), (d ≠ 0 ∨ 2 ≤ n) →
      ∃ N₀, ∀ N, N₀ ≤ N → Polynomial.derivative (C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k q)
          (Fin.snoc (α := fun _ => H) (fun i => φ (w i)) (φ o))) =
      ∑ j ∈ Finset.range N, ∑ z ∈ Finset.range (D + 1) ×ˢ (Finset.univ : Finset A),
        flowCoefficient tp j z *
        (C (n + 2) d (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q))
            (Fin.cons (α := fun _ => H) (ch z.2 z.1)
              (Fin.snoc (α := fun _ => H) (fun i => φ (w i)) (φ o))) -
          (∑ r : Fin n, if 1 ≤ k r + j then
            C (n + 1) d (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q)
              (Fin.snoc (α := fun _ => H) (Function.update (fun i => φ (w i)) r
                (ch z.2 z.1 * φ (w r))) (φ o)) else 0) -
          (if 1 ≤ q + j then
            C (n + 1) d (Fin.snoc (α := fun _ => ℕ) k (q + j - 1))
              (Fin.snoc (α := fun _ => H) (fun i => φ (w i)) (ch z.2 z.1 * φ o)) else 0) +
          ∑ dd ∈ sp d, ∑ m ∈ Finset.range (j - 1), (-1) ^ m * ∑ S : Finset (Fin n),
            (((-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) S Sᶜ : ℤ) :
              Polynomial (Polynomial ℂ)) *
            ∑ e : I, (-1) ^ deg e *
              (C (S.card + 1) dd.1
                (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
                (Fin.snoc (α := fun _ => H) (fun i => φ (w (S.orderEmbOfFin rfl i))) (φ e)) *
              ∑ y ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
                (lambdaConst ((-1) ^ y.1 * (y.1.factorial : ℂ)⁻¹) y.2 * Polynomial.X ^ y.1) *
                C (Sᶜ.card + 2) dd.2
                  (Fin.cons (α := fun _ => ℕ) (j - 2 - m) (Fin.snoc (α := fun _ => ℕ)
                    (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q))
                  (Fin.cons (α := fun _ => H) (ch z.2 z.1 * ((T ^ y.1).coeff y.2 * φd e))
                    (Fin.snoc (α := fun _ => H)
                      (fun i => φ (w (Sᶜ.orderEmbOfFin rfl i))) (φ o))))))

include hδ hT hTD hTc hz hchc hchp hTch hsp0 h02 h30 hflow in
/-- The flow of the numerical correlators with a distinguished output, including the unstable terms
in degree zero. -/
theorem numeric_flow (G : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → ℕ × I → Polynomial (Polynomial ℂ))
    (hG : ∀ n d w k o, G n d w k o = outputCorrelator deg (dualOutput φ φd D T)
      (fun n d w k => C n d k fun i => φ (w i)) n d w k o)
    (m : ℕ) (w : Fin m → I) (k : Fin m → ℕ) (q : ℕ) (b : I) (d : Γ) : ∃ N₀, ∀ M, N₀ ≤ M →
      Polynomial.derivative (G m d w k (q, b)) =
      ∑ j ∈ Finset.range M,
        (∑ μ, (∑ b', Polynomial.C (flowMatrix φ D ch tp j μ b') *
              Polynomial.C (Polynomial.C (φ.repr 1 b'))) *
            G (m + 1) d (Fin.cons (α := fun _ => I) μ w)
            (Fin.cons (α := fun _ => ℕ) j k) (q, b) -
          (∑ r, if 1 ≤ k r + j then ∑ μ, Polynomial.C (flowMatrix φ D ch tp j μ (w r)) *
            G m d (Function.update w r μ) (Function.update k r (k r + j - 1)) (q, b) else 0) -
          (if 1 ≤ q + j then ∑ b', Polynomial.C (flowMatrix φ D ch tp j b b') *
            G m d w k (q + j - 1, b') else 0) +
          ∑ dd ∈ sp d, ∑ m' ∈ Finset.range (j - 1), (-1) ^ m' * ∑ Y : Finset (Fin m),
            (((-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) Y Yᶜ : ℤ) :
              Polynomial (Polynomial ℂ)) *
            ∑ μ, (∑ b', Polynomial.C (flowMatrix φ D ch tp j μ b') * G Y.card dd.1
              (fun i => w (Y.orderEmbOfFin rfl i)) (fun i => k (Y.orderEmbOfFin rfl i)) (m', b')) *
              G (Yᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Yᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Yᶜ.orderEmbOfFin rfl i)))
                (q, b)) +
      2 * ∑ b', Polynomial.C (flowMatrix φ D ch tp 1 b b') * G m d w k (q, b') -
      if d = 0 then ∑ r : Fin m, (if m = 1 then
        (if k r = 0 ∧ q = 0 then Polynomial.C (flowMatrix φ D ch tp 0 b (w r)) else 0) else 0)
        else 0 := by
  obtain rfl : G = outputCorrelator deg (dualOutput φ φd D T)
      (fun n d w k => C n d k fun i => φ (w i)) := by
    funext n d w k o
    exact hG n d w k o
  by_cases hst : d ≠ 0 ∨ 2 ≤ m
  · choose N hN using fun o => hflow m d w k o q hst
    refine ⟨Finset.univ.sup N, fun M hM => ?_⟩
    have hcor : (if d = 0 then ∑ r : Fin m, (if m = 1 then (if k r = 0 ∧ q = 0 then
        Polynomial.C (flowMatrix φ D ch tp 0 b (w r)) else 0) else 0) else 0) = 0 := by
      rcases hst with h | h
      · rw [ite_eq_right h]
      · have h1 : m ≠ 1 := by omega
        simp only [h1, ite_false, Finset.sum_const_zero, ite_self]
    rw [hcor, sub_zero]
    exact derivation_outputCorrelator deg (dualOutput φ φd D T) _
      (Polynomial.derivative : Polynomial (Polynomial ℂ) →ₗ[Polynomial ℂ] _).toAddMonoidHom
      (fun x y => Polynomial.derivative_mul)
      (fun n => by
        have h : ((-1) ^ n : Polynomial (Polynomial ℂ)) = Polynomial.C ((-1) ^ n) := by simp
        rw [h]
        exact Polynomial.derivative_C) M
      (fun j a b => Polynomial.C (flowMatrix φ D ch tp j a b))
      (fun j μ => ∑ b', Polynomial.C (flowMatrix φ D ch tp j μ b') *
        Polynomial.C (Polynomial.C (φ.repr 1 b')))
      (fun j b μ => output_matrix_dual φ φd J hδ deg _ (fun z : ℕ × A => ch z.2 z.1)
        (fun z x => hchc z.2 z.1 x) (fun z a b => hchp z.2 z.1 a b) (flowCoefficient tp j) _ _
        (fun y : ℕ × ℕ => (T ^ y.1).coeff y.2) _ (dualOutput φ φd D T)
        (fun a b => C_flowMatrix φ D ch tp j a b) (dualOutput_def φ φd D T) b μ)
      (fun b e => derivative_dualOutput φ φd D T hT hTD ch tp hTch b e) sp m d w k q
      (fun Y => (((-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) Y Yᶜ : ℤ) :
        Polynomial (Polynomial ℂ)))
      (fun o => basis_flow φ φd C _ (fun _ _ _ _ => rfl) _ M _
        (fun z : ℕ × A => ch z.2 z.1) (flowCoefficient tp) _ _
        (fun y : ℕ × ℕ => (T ^ y.1).coeff y.2) _ (fun j a b => C_flowMatrix φ D ch tp j a b) _
        (fun j a => flowMatrix_unit φ D ch tp j a) _ (dualOutput_def φ φd D T) sp deg d w k q o _
        (hN o M (le_trans (Finset.le_sup (Finset.mem_univ o)) hM))) b
  · rw [not_or, not_not, not_le] at hst
    obtain ⟨rfl, hm⟩ := hst
    have hG0 : ∀ n, n ≤ 1 → ∀ w k o, outputCorrelator deg (dualOutput φ φd D T)
        (fun n d w k => C n d k fun i => φ (w i)) n 0 w k o = 0 := fun n hn w k o =>
      outputCorrelator_eq_zero deg _ _ n 0 w k o fun v => h02 _ _ _ (by omega)
    refine ⟨1, fun M hM => ?_⟩
    rw [hG0 m (by omega), Polynomial.derivative_zero, ite_eq_left rfl]
    simp only [hG0 m (by omega), mul_zero, Finset.sum_const_zero, ite_self, sub_zero, add_zero]
    have hsplit : ∀ j, ∑ dd ∈ sp 0, ∑ m' ∈ Finset.range (j - 1), (-1) ^ m' *
        ∑ Y : Finset (Fin m), (((-1 : ℤ) ^ inversionCount (fun i => (deg (w i) : ℤ)) Y Yᶜ : ℤ) :
              Polynomial (Polynomial ℂ)) *
            ∑ μ, (∑ b', Polynomial.C (flowMatrix φ D ch tp j μ b') *
              outputCorrelator deg (dualOutput φ φd D T)
              (fun n d w k => C n d k fun i => φ (w i)) Y.card dd.1
              (fun i => w (Y.orderEmbOfFin rfl i)) (fun i => k (Y.orderEmbOfFin rfl i)) (m', b')) *
              outputCorrelator deg (dualOutput φ φd D T)
              (fun n d w k => C n d k fun i => φ (w i)) (Yᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Yᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m') (fun i => k (Yᶜ.orderEmbOfFin rfl i)))
                (q, b) = 0 := by
      intro j
      refine Finset.sum_eq_zero fun dd hdd => Finset.sum_eq_zero fun m' _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro Y _
      rw [Finset.sum_eq_zero, mul_zero]
      intro μ _
      rw [Finset.sum_eq_zero, zero_mul]
      intro b' _
      have h1 : Y.card ≤ 1 := by
        have := Y.card_le_univ
        rw [Fintype.card_fin] at this
        omega
      rw [hsp0 dd hdd, hG0 _ h1, mul_zero]
    simp only [hsplit, add_zero]
    symm
    rw [sub_eq_zero]
    interval_cases m
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun μ _ => ?_
      rw [hG0 1 le_rfl, mul_zero]
    · have hne : ∀ j, ¬ (j = 0 ∧ k 0 = 0 ∧ q = 0) → ∀ μ, outputCorrelator deg
          (dualOutput φ φd D T) (fun n d w k => C n d k fun i => φ (w i)) (1 + 1) 0
          (Fin.cons (α := fun _ => I) μ w) (Fin.cons (α := fun _ => ℕ) j k) (q, b) = 0 := by
        intro j hj μ
        refine outputCorrelator_eq_zero deg _ _ _ 0 _ _ _ fun v => ?_
        refine (h30 _ _).trans (ite_eq_right fun h => hj ?_)
        exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
      simp only [Fin.sum_univ_one, ite_true]
      by_cases hkq : k 0 = 0 ∧ q = 0
      · rw [ite_eq_left hkq, Finset.sum_eq_single 0
          (fun j _ hj => Finset.sum_eq_zero fun μ _ => by
            rw [hne j (fun h => hj h.1) μ, mul_zero])
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
          ← three_point_flow φ φd J hδ deg D T hT hTD hTc ch tp hz (C 3 0) h30 w b]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [outputCorrelator_def]
        have hk0 : (Fin.snoc (α := fun _ => ℕ) (Fin.cons (α := fun _ => ℕ) 0 k) (q, b).1 :
            Fin 3 → ℕ) = 0 := by
          funext i
          fin_cases i
          · rfl
          · exact hkq.1
          · exact hkq.2
        rw [hk0]
      · rw [ite_eq_right hkq]
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun μ _ => by
          rw [hne j (fun h => hkq h.2) μ, mul_zero]

end Setup

end HodgeAtoms.QRR
