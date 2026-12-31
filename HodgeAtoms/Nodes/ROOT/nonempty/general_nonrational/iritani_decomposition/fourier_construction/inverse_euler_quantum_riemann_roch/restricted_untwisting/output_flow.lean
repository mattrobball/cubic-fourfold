module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.flow_reindexing
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] {Γ : Type*}

/-- The correlators with a distinguished output: the last insertion runs over a basis and is paired
with a matrix `γ` of dual classes, with the Koszul sign. -/
def outputCorrelator (deg : I → ℕ) (γ : I → I → R)
    (c : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → R) (n : ℕ) (d : Γ) (w : Fin n → I) (k : Fin n → ℕ)
    (o : ℕ × I) : R :=
  ∑ e, (-1) ^ deg e * (γ o.2 e *
    c (n + 1) d (Fin.snoc (α := fun _ => I) w e) (Fin.snoc (α := fun _ => ℕ) k o.1))

theorem outputCorrelator_def (deg : I → ℕ) (γ : I → I → R)
    (c : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → R) (n : ℕ) (d : Γ) (w : Fin n → I) (k : Fin n → ℕ)
    (o : ℕ × I) : outputCorrelator deg γ c n d w k o = ∑ e, (-1) ^ deg e * (γ o.2 e *
      c (n + 1) d (Fin.snoc (α := fun _ => I) w e) (Fin.snoc (α := fun _ => ℕ) k o.1)) := by rfl

/-- The flow of correlators in a basis gives the flow of the correlators with a distinguished
output. -/
theorem derivation_outputCorrelator [DecidableEq I] (deg : I → ℕ) (γ : I → I → R)
    (c : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → R) (D : R →+ R)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) (hD1 : ∀ n : ℕ, D ((-1) ^ n) = 0)
    (N : ℕ) (P : ℕ → I → I → R) (pe : ℕ → I → R)
    (hdual : ∀ j b μ, ∑ e, (-1) ^ deg e * (γ b e * P j μ e) =
      (-1) ^ deg μ * ∑ b', P j b b' * γ b' μ)
    (hγ : ∀ b e, D (γ b e) = 2 * ∑ b', P 1 b b' * γ b' e)
    (sp : Γ → Finset (Γ × Γ)) (n : ℕ) (d : Γ) (w : Fin n → I) (k : Fin n → ℕ) (q : ℕ)
    (sg : Finset (Fin n) → R)
    (hflow : ∀ o, D (c (n + 1) d (Fin.snoc (α := fun _ => I) w o)
        (Fin.snoc (α := fun _ => ℕ) k q)) =
      ∑ j ∈ Finset.range N,
        (∑ μ, pe j μ * c (n + 2) d (Fin.cons (α := fun _ => I) μ (Fin.snoc (α := fun _ => I) w o))
            (Fin.cons (α := fun _ => ℕ) j (Fin.snoc (α := fun _ => ℕ) k q)) -
          (∑ r, if 1 ≤ k r + j then ∑ μ, P j μ (w r) *
            c (n + 1) d (Fin.snoc (α := fun _ => I) (Function.update w r μ) o)
              (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q) else 0) -
          (if 1 ≤ q + j then ∑ μ, P j μ o * c (n + 1) d (Fin.snoc (α := fun _ => I) w μ)
            (Fin.snoc (α := fun _ => ℕ) k (q + j - 1)) else 0) +
          ∑ dd ∈ sp d, ∑ m ∈ Finset.range (j - 1), (-1) ^ m * ∑ S : Finset (Fin n), sg S *
            ∑ e, (-1) ^ deg e * (c (S.card + 1) dd.1
              (Fin.snoc (α := fun _ => I) (fun i => w (S.orderEmbOfFin rfl i)) e)
              (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m) *
              ∑ μ, (∑ b', P j μ b' * γ b' e) * c (Sᶜ.card + 2) dd.2
                (Fin.cons (α := fun _ => I) μ
                  (Fin.snoc (α := fun _ => I) (fun i => w (Sᶜ.orderEmbOfFin rfl i)) o))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m)
                  (Fin.snoc (α := fun _ => ℕ) (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q)))))
    (b : I) :
    D (outputCorrelator deg γ c n d w k (q, b)) =
      ∑ j ∈ Finset.range N,
        (∑ μ, pe j μ * outputCorrelator deg γ c (n + 1) d (Fin.cons (α := fun _ => I) μ w)
            (Fin.cons (α := fun _ => ℕ) j k) (q, b) -
          (∑ r, if 1 ≤ k r + j then ∑ μ, P j μ (w r) *
            outputCorrelator deg γ c n d (Function.update w r μ)
              (Function.update k r (k r + j - 1)) (q, b) else 0) -
          (if 1 ≤ q + j then ∑ b', P j b b' * outputCorrelator deg γ c n d w k (q + j - 1, b')
            else 0) +
          ∑ dd ∈ sp d, ∑ m ∈ Finset.range (j - 1), (-1) ^ m * ∑ S : Finset (Fin n), sg S *
            ∑ μ, (∑ b', P j μ b' * outputCorrelator deg γ c S.card dd.1
              (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) (m, b')) *
              outputCorrelator deg γ c (Sᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m) (fun i => k (Sᶜ.orderEmbOfFin rfl i)))
                (q, b)) +
      2 * ∑ b', P 1 b b' * outputCorrelator deg γ c n d w k (q, b') := by
  have sc : ∀ {m : ℕ} (μ : I) (v : Fin m → I) (e : I),
      (Fin.cons (α := fun _ => I) μ (Fin.snoc (α := fun _ => I) v e) : Fin (m + 2) → I) =
        Fin.snoc (α := fun _ => I) (Fin.cons (α := fun _ => I) μ v) e := fun μ v e =>
    Fin.cons_snoc_eq_snoc_cons (β := I) μ v e
  have scn : ∀ {m : ℕ} (μ : ℕ) (v : Fin m → ℕ) (e : ℕ),
      (Fin.cons (α := fun _ => ℕ) μ (Fin.snoc (α := fun _ => ℕ) v e) : Fin (m + 2) → ℕ) =
        Fin.snoc (α := fun _ => ℕ) (Fin.cons (α := fun _ => ℕ) μ v) e := fun μ v e =>
    Fin.cons_snoc_eq_snoc_cons (β := ℕ) μ v e
  have h2 : ∀ j (r : Fin n), ∑ e, (-1) ^ deg e * (γ b e * if 1 ≤ k r + j then ∑ μ, P j μ (w r) *
      c (n + 1) d (Fin.snoc (α := fun _ => I) (Function.update w r μ) e)
        (Fin.snoc (α := fun _ => ℕ) (Function.update k r (k r + j - 1)) q) else 0) =
      if 1 ≤ k r + j then ∑ μ, P j μ (w r) *
            outputCorrelator deg γ c n d (Function.update w r μ)
              (Function.update k r (k r + j - 1)) (q, b) else 0 := by
    intro j r
    split_ifs with h
    · simp only [sum_mul_mul_sum_exchange, sum_mul_mul_const_exchange, outputCorrelator_def]
    · simp
  have h3 : ∀ j, ∑ e, (-1) ^ deg e * (γ b e * if 1 ≤ q + j then ∑ μ, P j μ e *
      c (n + 1) d (Fin.snoc (α := fun _ => I) w μ) (Fin.snoc (α := fun _ => ℕ) k (q + j - 1))
        else 0) =
      if 1 ≤ q + j then ∑ b', P j b b' * outputCorrelator deg γ c n d w k (q + j - 1, b')
            else 0 := by
    intro j
    split_ifs with h
    · rw [sum_mul_mul_sum_exchange]
      have h1 : ∀ μ, ∑ e, (-1) ^ deg e * (γ b e * (P j μ e * c (n + 1) d
          (Fin.snoc (α := fun _ => I) w μ) (Fin.snoc (α := fun _ => ℕ) k (q + j - 1)))) =
          ∑ b', P j b b' * ((-1) ^ deg μ * (γ b' μ * c (n + 1) d
          (Fin.snoc (α := fun _ => I) w μ) (Fin.snoc (α := fun _ => ℕ) k (q + j - 1)))) := by
        intro μ
        have := congrArg (· * c (n + 1) d (Fin.snoc (α := fun _ => I) w μ)
          (Fin.snoc (α := fun _ => ℕ) k (q + j - 1))) (hdual j b μ)
        simp only [Finset.sum_mul, Finset.mul_sum] at this
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
          (this.trans (Finset.sum_congr rfl fun e _ => ?_)) <;> ring
      rw [Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_comm]
      simp only [outputCorrelator_def, Finset.mul_sum]
    · simp
  have h4 : ∀ (j m : ℕ) (dd : Γ × Γ) (S : Finset (Fin n)),
      ∑ o, (-1) ^ deg o * (γ b o * ∑ e, (-1) ^ deg e * (c (S.card + 1) dd.1
              (Fin.snoc (α := fun _ => I) (fun i => w (S.orderEmbOfFin rfl i)) e)
              (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m) *
              ∑ μ, (∑ b', P j μ b' * γ b' e) * c (Sᶜ.card + 2) dd.2
                (Fin.cons (α := fun _ => I) μ
                  (Fin.snoc (α := fun _ => I) (fun i => w (Sᶜ.orderEmbOfFin rfl i)) o))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m)
                  (Fin.snoc (α := fun _ => ℕ) (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q)))) =
      ∑ μ, (∑ b', P j μ b' * outputCorrelator deg γ c S.card dd.1
              (fun i => w (S.orderEmbOfFin rfl i)) (fun i => k (S.orderEmbOfFin rfl i)) (m, b')) *
              outputCorrelator deg γ c (Sᶜ.card + 1) dd.2
                (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i)))
                (Fin.cons (α := fun _ => ℕ) (j - 2 - m) (fun i => k (Sᶜ.orderEmbOfFin rfl i)))
                (q, b) := by
    intro j m dd S
    simp only [sum_mul_mul_sum_exchange, sum_mul_mul_const_exchange]
    simp only [outputCorrelator_def, sc, scn]
    set A : I → R := fun e => c (S.card + 1) dd.1
              (Fin.snoc (α := fun _ => I) (fun i => w (S.orderEmbOfFin rfl i)) e)
              (Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m)
    set X : I → R := fun μ => ∑ e, (-1) ^ deg e * (γ b e * c (Sᶜ.card + 2) dd.2
                (Fin.snoc (α := fun _ => I)
                  (Fin.cons (α := fun _ => I) μ (fun i => w (Sᶜ.orderEmbOfFin rfl i))) e)
                (Fin.snoc (α := fun _ => ℕ) (Fin.cons (α := fun _ => ℕ) (j - 2 - m)
                  (fun i => k (Sᶜ.orderEmbOfFin rfl i))) q))
    change ∑ μ, ∑ e, (-1) ^ deg e * (A e * ((∑ b', P j μ b' * γ b' e) * X μ)) =
      ∑ μ, (∑ b', P j μ b' * ∑ e, (-1) ^ deg e * (γ b' e * A e)) * X μ
    clear_value A X
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  have h5 : ∑ e, (-1) ^ deg e * (D (γ b e) * c (n + 1) d (Fin.snoc (α := fun _ => I) w e)
      (Fin.snoc (α := fun _ => ℕ) k q)) =
      2 * ∑ b', P 1 b b' * outputCorrelator deg γ c n d w k (q, b') := by
    simp only [hγ, outputCorrelator_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [outputCorrelator_def, map_sum]
  simp only [hD, hD1, zero_mul, zero_add, mul_add, Finset.sum_add_distrib]
  rw [h5, add_comm]
  congr 1
  simp only [hflow]
  rw [sum_mul_mul_sum_exchange, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · congr 1
      · simp only [sum_mul_mul_sum_exchange, sum_mul_mul_const_exchange, outputCorrelator_def, sc, scn]
      · rw [sum_mul_mul_sum_exchange]
        exact Finset.sum_congr rfl fun r _ => h2 j r
    · exact h3 j
  · simp only [sum_mul_mul_sum_exchange, sum_mul_mul_const_exchange]
    refine Finset.sum_congr rfl fun dd _ => Finset.sum_congr rfl fun m _ => ?_
    refine congrArg _ (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
    rw [← h4 j m dd S]
    simp only [sum_mul_mul_sum_exchange, sum_mul_mul_const_exchange]

end HodgeAtoms.QRR
