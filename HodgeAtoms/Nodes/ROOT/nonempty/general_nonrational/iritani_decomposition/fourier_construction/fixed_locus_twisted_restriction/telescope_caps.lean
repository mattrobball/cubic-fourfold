module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Regular.Basic

public section

namespace HodgeAtoms

/-- Compose the comparisons at successive cuts. At each cut the products before and after differ
by a smoothing factor and a node factor. Cancelling the intermediate factors `G₀` gives the
comparison between the first and the last stage. -/
theorem bigJFixed_telescope_caps {R : Type*} [Monoid R] {m : ℕ} (G₀ G₁ : Fin (m + 1) → R)
    (S N : Fin m → R)
    (step : ∀ j, G₀ j.succ * S j * G₁ j.castSucc = G₀ j.castSucc * N j * G₁ j.succ)
    (reg : ∀ j : Fin m, IsLeftRegular (G₀ j.castSucc))
    (hGG : ∀ i j, Commute (G₀ i) (G₀ j)) (hGS : ∀ i j, Commute (G₀ i) (S j))
    (hGN : ∀ i j, Commute (G₀ i) (N j)) (hSS : ∀ i j, Commute (S i) (S j))
    (hSN : ∀ i j, Commute (S i) (N j)) :
    G₀ (Fin.last m) * (List.ofFn S).prod * G₁ 0 =
      G₀ 0 * (List.ofFn N).prod * G₁ (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i => G₀ i.castSucc) (fun i => G₁ i.castSucc) (fun i => S i.castSucc)
      (fun i => N i.castSucc) (fun j => step j.castSucc) (fun j => reg j.castSucc)
      (fun _ _ => hGG _ _) (fun _ _ => hGS _ _) (fun _ _ => hGN _ _) (fun _ _ => hSS _ _)
      (fun _ _ => hSN _ _)
    have t := step (Fin.last m)
    have prodN {x : R} (hx : ∀ j, Commute x (N j)) :
        Commute x (List.ofFn fun i : Fin m => N i.castSucc).prod := by
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact hx _
    have prodS : Commute (List.ofFn fun i : Fin m => S i.castSucc).prod (S (Fin.last m)) := by
      refine Commute.list_prod_left _ _ fun y hy => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact hSS _ _
    have c₁ := hGG (Fin.last m).castSucc (Fin.last m).succ
    have c₂ := hGS (Fin.last m).castSucc (Fin.last m)
    have c₃ := (hGG (Fin.last m).castSucc 0).mul_right (prodN (hGN (Fin.last m).castSucc))
    have c₄ := ((hGG (Fin.last m).succ 0).mul_right (prodN (hGN (Fin.last m).succ))).mul_left
      ((hGS 0 (Fin.last m)).symm.mul_right (prodN (hSN (Fin.last m))))
    simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.castSucc_zero, Fin.succ_last] at h t c₁ c₂ c₃ c₄ ⊢
    generalize (List.ofFn fun i : Fin m => S i.castSucc).prod = P at *
    generalize (List.ofFn fun i : Fin m => N i.castSucc).prod = Q at *
    apply reg (Fin.last m)
    change G₀ (Fin.last m).castSucc * _ = G₀ (Fin.last m).castSucc * _
    generalize G₀ (Fin.last m).castSucc = a at *
    calc a * (G₀ (Fin.last (m + 1)) * (P * S (Fin.last m)) * G₁ 0)
        = G₀ (Fin.last (m + 1)) * S (Fin.last m) * (a * P * G₁ 0) := by
          rw [prodS.eq]
          simp only [← mul_assoc]
          rw [c₁.eq, mul_assoc _ a, c₂.eq]
          simp only [mul_assoc]
      _ = G₀ 0 * Q * (G₀ (Fin.last (m + 1)) * S (Fin.last m) * G₁ (Fin.last m).castSucc) := by
          rw [h, ← mul_assoc, c₄.eq, mul_assoc]
      _ = a * (G₀ 0 * (Q * N (Fin.last m)) * G₁ (Fin.last (m + 1))) := by
          rw [t]
          simp only [← mul_assoc]
          rw [mul_assoc a, c₃.eq]

end HodgeAtoms
