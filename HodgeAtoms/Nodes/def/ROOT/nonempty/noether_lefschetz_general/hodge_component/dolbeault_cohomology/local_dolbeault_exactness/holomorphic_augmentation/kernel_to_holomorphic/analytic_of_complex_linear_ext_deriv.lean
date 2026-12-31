module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Data.Fin.Tuple.Basic

public section

/-- Flat model analyticity: if a real differential form on an open subset of
`Fin n → ℂ` is differentiable, complex-linear in each slot, and its exterior
derivative is complex-linear in each slot, then evaluating the form on any
fixed tuple of vectors is complex-analytic. -/
theorem HodgeAtoms.analyticOnNhd_of_complexLinear_extDeriv
    {n p : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {A : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ}
    (hAdiff : ∀ x ∈ U, DifferentiableAt ℝ A x)
    (hAlin : ∀ x ∈ U, ∀ (i : Fin p) (w : Fin p → (Fin n → ℂ)) (c : ℂ),
        A x (Function.update w i (c • w i)) = c • A x w)
    (hDlin : ∀ x ∈ U, ∀ (i : Fin (p + 1)) (w : Fin (p + 1) → (Fin n → ℂ)) (c : ℂ),
        extDeriv A x (Function.update w i (c • w i)) = c • extDeriv A x w)
    (v : Fin p → (Fin n → ℂ)) :
    AnalyticOnNhd ℂ (fun x => A x v) U := by
  have hFdiff : ∀ x ∈ U, DifferentiableAt ℝ (fun y => A y v) x :=
    fun x hx => (hAdiff x hx).continuousAlternatingMap_apply_const v
  have hscale_succ : ∀ (m : ℕ)
      (A' : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ)
      (x : Fin n → ℂ), x ∈ U → DifferentiableAt ℝ A' x →
      (∀ y ∈ U, ∀ (i : Fin (m + 1)) (w : Fin (m + 1) → (Fin n → ℂ)) (c : ℂ),
          A' y (Function.update w i (c • w i)) = c • A' y w) →
      (∀ (i : Fin (m + 2)) (w : Fin (m + 2) → (Fin n → ℂ)) (c : ℂ),
          extDeriv A' x (Function.update w i (c • w i)) = c • extDeriv A' x w) →
      ∀ (v' : Fin (m + 1) → (Fin n → ℂ)) (c : ℂ) (u : Fin n → ℂ),
        fderiv ℝ (fun y => A' y v') x (c • u)
          = c • fderiv ℝ (fun y => A' y v') x u := by
    intro m A' x hx hdiff' hAlin' hDlin' v' c u
    have hcons : ∀ t : Fin m → (Fin n → ℂ),
        (Fin.cons (c • u) t : Fin (m + 1) → (Fin n → ℂ))
          = Function.update (Fin.cons u t : Fin (m + 1) → (Fin n → ℂ)) 0 (c • u) := by
      intro t
      funext k
      cases k using Fin.cases <;> simp
    have htail : ∀ j : Fin (m + 1),
        fderiv ℝ (fun y => A' y (Fin.cons (c • u) (j.removeNth v'))) x (v' j)
          = c • fderiv ℝ (fun y => A' y (Fin.cons u (j.removeNth v'))) x (v' j) := by
      intro j
      have hG : DifferentiableAt ℝ
          (fun y => A' y (Fin.cons u (j.removeNth v'))) x :=
        hdiff'.continuousAlternatingMap_apply_const _
      have heq : (fun y => A' y (Fin.cons (c • u) (j.removeNth v')))
          =ᶠ[nhds x] (fun y => c • A' y (Fin.cons u (j.removeNth v'))) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [hcons (j.removeNth v')]
        exact hAlin' y hy 0 _ c
      have hsmul : fderiv ℝ
            (c • (fun y => A' y (Fin.cons u (j.removeNth v')))) x (v' j)
          = c • fderiv ℝ (fun y => A' y (Fin.cons u (j.removeNth v'))) x (v' j) := by
        rw [fderiv_const_smul hG]
        rfl
      rw [heq.fderiv_eq]
      exact hsmul
    have hexp : ∀ w0 : Fin n → ℂ, extDeriv A' x (Fin.cons w0 v')
        = fderiv ℝ (fun y => A' y v') x w0
          + ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j.val + 1)
            • fderiv ℝ (fun y => A' y (Fin.cons w0 (j.removeNth v'))) x (v' j) := by
      intro w0
      rw [extDeriv_apply hdiff' (Fin.cons w0 v'), Fin.sum_univ_succ]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro j _
        simp [Fin.removeNth_succ_cons]
    have hD0 : extDeriv A' x (Fin.cons (c • u) v')
        = c • extDeriv A' x (Fin.cons u v') := by
      have hcons1 : ∀ t : Fin (m + 1) → (Fin n → ℂ),
          (Fin.cons (c • u) t : Fin (m + 2) → (Fin n → ℂ))
            = Function.update (Fin.cons u t : Fin (m + 2) → (Fin n → ℂ)) 0 (c • u) := by
        intro t
        funext k
        cases k using Fin.cases <;> simp
      rw [hcons1 v']
      exact hDlin' 0 _ c
    rw [hexp (c • u), hexp u, smul_add] at hD0
    have hsum : (∑ j : Fin (m + 1), (-1 : ℝ) ^ (j.val + 1)
          • fderiv ℝ (fun y => A' y (Fin.cons (c • u) (j.removeNth v'))) x (v' j))
        = c • ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j.val + 1)
          • fderiv ℝ (fun y => A' y (Fin.cons u (j.removeNth v'))) x (v' j) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [htail j]
      exact smul_comm _ _ _
    rw [hsum] at hD0
    exact add_right_cancel_iff.mp hD0
  have hscale : ∀ x ∈ U, ∀ (c : ℂ) (u : Fin n → ℂ),
      fderiv ℝ (fun y => A y v) x (c • u)
        = c • fderiv ℝ (fun y => A y v) x u := by
    intro x hx c u
    by_cases hp : p = 0
    · subst hp
      have hcons0 : (Fin.cons (c • u) v : Fin 1 → (Fin n → ℂ))
          = Function.update (Fin.cons u v : Fin 1 → (Fin n → ℂ)) 0 (c • u) := by
        funext k
        cases k using Fin.cases <;> simp
      have hD0 : extDeriv A x (Fin.cons (c • u) v)
          = c • extDeriv A x (Fin.cons u v) := by
        rw [hcons0]
        exact hDlin x hx 0 _ c
      have hexp0 : ∀ w0 : Fin n → ℂ, extDeriv A x (Fin.cons w0 v)
          = fderiv ℝ (fun y => A y v) x w0 := by
        intro w0
        rw [extDeriv_apply (hAdiff x hx) (Fin.cons w0 v)]
        simp
      rw [hexp0 (c • u), hexp0 u] at hD0
      exact hD0
    · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
      exact hscale_succ m A x hx (hAdiff x hx) hAlin
        (fun i w c => hDlin x hx i w c) v c u
  have hCdiff : DifferentiableOn ℂ (fun y => A y v) U := by
    intro x hx
    set Lr := fderiv ℝ (fun y => A y v) x with hLr
    have hscale_x : ∀ (c : ℂ) (u : Fin n → ℂ), Lr (c • u) = c • Lr u :=
      fun c u => hscale x hx c u
    let Lc : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun u => Lr u
        map_add' := fun u w => Lr.map_add u w
        map_smul' := by
          intro c u
          simpa using hscale_x c u }
    let LC : (Fin n → ℂ) →L[ℂ] ℂ := ⟨Lc, Lr.continuous⟩
    have hrestr : LC.restrictScalars ℝ = Lr := by
      ext u
      rfl
    have hHas : HasFDerivAt (fun y => A y v) LC x :=
      hasFDerivAt_of_restrictScalars ℝ (hFdiff x hx).hasFDerivAt hrestr
    exact hHas.differentiableAt.differentiableWithinAt
  exact hCdiff.analyticOnNhd_of_finiteDimensional hU

end
