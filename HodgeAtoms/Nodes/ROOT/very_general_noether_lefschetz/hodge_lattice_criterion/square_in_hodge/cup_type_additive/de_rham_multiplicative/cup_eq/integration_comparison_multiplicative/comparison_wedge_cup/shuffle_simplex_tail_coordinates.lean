module

public import TauCeti.Geometry.Convex.FullSimplex

public section

namespace HodgeAtoms

/-- Tail coordinates of the ambient simplex map: the coordinates of
`TauCeti.simplexMapAmbient f z` at indices at least `j` sum to the coordinates
of `z` at indices at least `a j`, whenever `(a j).val < i.val` holds exactly
when `j.val < (f i).val`. -/
theorem shuffleSimplex_tailCoordinates {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (a : Fin n → Fin m)
    (h : ∀ i j, (a j).val < i.val ↔ j.val < (f i).val)
    (z : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k => j ≤ k), TauCeti.simplexMapAmbient f z k) =
      ∑ k ∈ Finset.univ.filter (fun k => a j ≤ k), z k := by
  have hinner : ∀ i : Fin (m + 1),
      (∑ k ∈ Finset.univ.filter (fun k => j ≤ k),
        if f i = k.succ then
          Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i else 0) =
      if j.val < (f i).val then
        Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i else 0 := by
    intro i
    by_cases hj : j.val < (f i).val
    · have hval : 0 < (f i).val := lt_of_le_of_lt (Nat.zero_le _) hj
      let k0 : Fin n := ⟨(f i).val - 1, by have hlt := (f i).isLt; omega⟩
      have hk0val : k0.val = (f i).val - 1 := rfl
      have hk0succ : f i = k0.succ := by
        apply Fin.ext
        simp only [Fin.val_succ, hk0val]
        omega
      have hk0mem : k0 ∈ Finset.univ.filter (fun k => j ≤ k) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.le_iff_val_le_val, hk0val]
        omega
      rw [Finset.sum_eq_single k0]
      · rw [if_pos hk0succ, if_pos hj]
      · intro k _ hkne
        have hne : f i ≠ k.succ := by
          intro hfi
          apply hkne
          apply Fin.ext
          have hvaleq := congrArg Fin.val hfi
          simp only [Fin.val_succ] at hvaleq
          omega
        simp [hne]
      · intro hnot
        exact absurd hk0mem hnot
    · have hzero : ∀ k ∈ Finset.univ.filter (fun k => j ≤ k),
          (if f i = k.succ then
            Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i else 0) = 0 := by
        intro k hk
        rw [Finset.mem_filter] at hk
        have hjk : j.val ≤ k.val := Fin.le_iff_val_le_val.mp hk.2
        by_cases hfi : f i = k.succ
        · have hvaleq := congrArg Fin.val hfi
          simp only [Fin.val_succ] at hvaleq
          exfalso
          exact hj (by omega)
        · simp [hfi]
      rw [Finset.sum_eq_zero hzero, if_neg hj]
  calc (∑ k ∈ Finset.univ.filter (fun k => j ≤ k), TauCeti.simplexMapAmbient f z k)
      = ∑ k ∈ Finset.univ.filter (fun k => j ≤ k),
          ∑ i ∈ Finset.univ.filter (fun i => f i = k.succ),
            Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i := by
        apply Finset.sum_congr rfl
        intro k _
        exact TauCeti.simplexMapAmbient_apply f z k
    _ = ∑ k ∈ Finset.univ.filter (fun k => j ≤ k),
          ∑ i : Fin (m + 1),
            if f i = k.succ then
              Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_filter]
    _ = ∑ i : Fin (m + 1),
          ∑ k ∈ Finset.univ.filter (fun k => j ≤ k),
            if f i = k.succ then
              Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin (m + 1),
          if j.val < (f i).val then
            Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact hinner i
    _ = ∑ i : Fin (m + 1),
          if (a j).val < i.val then
            Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ l, z l) (fun l => z l) i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hc : j.val < (f i).val
        · have hc' : (a j).val < i.val := (h i j).mpr hc
          rw [if_pos hc, if_pos hc']
        · have hc' : ¬ (a j).val < i.val := fun hlt => hc ((h i j).mp hlt)
          rw [if_neg hc, if_neg hc']
    _ = ∑ k ∈ Finset.univ.filter (fun k => a j ≤ k), z k := by
        rw [Finset.sum_filter, Fin.sum_univ_succ]
        have h0 : ¬ (a j).val < (0 : Fin (m + 1)).val := by simp
        rw [if_neg h0, zero_add]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : a j ≤ k
        · have hkval : (a j).val ≤ k.val := Fin.le_iff_val_le_val.mp hk
          have hlt : (a j).val < k.succ.val := by
            rw [Fin.val_succ]
            omega
          rw [if_pos hlt, if_pos hk, Fin.cons_succ]
        · have hkval : ¬ (a j).val ≤ k.val :=
            fun hle => hk (Fin.le_iff_val_le_val.mpr hle)
          have hlt : ¬ (a j).val < k.succ.val := by
            rw [Fin.val_succ]
            omega
          rw [if_neg hlt, if_neg hk]

end HodgeAtoms
