module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.FittingIdeal.Matrix
public import TauCeti.RingTheory.FittingIdeal.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

namespace HodgeAtoms

@[blueprint "coordinate_minors_ideal_eq"]
theorem coordinate_minors_ideal_eq {A : Type} [CommRing A] (x y : Fin 6 → A) :
    (LinearMap.range (Matrix.of fun (i : Fin 6) (j : Fin 2) => if j = 0 then x i else y i).mulVecLin).minorsIdeal 2 =
      Ideal.span (Set.range fun p : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} =>
        x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1) := by
  classical
  set M : Matrix (Fin 6) (Fin 2) A :=
    Matrix.of fun (i : Fin 6) (j : Fin 2) => if j = 0 then x i else y i with hMdef
  have hM0 : ∀ i : Fin 6, M i 0 = x i := by
    intro i
    simp [hMdef]
  have hM1 : ∀ i : Fin 6, M i 1 = y i := by
    intro i
    simp [hMdef]
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix M 2]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨r, c⟩, rfl⟩
    dsimp only
    have hFin : ∀ j : Fin 2, j = 0 ∨ j = 1 := by
      intro j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hFin (c 0) with h00 | h00 <;> rcases hFin (c 1) with h01 | h01
    · have hdet : (M.submatrix r c).det = 0 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, h00, h01, hM0]
        ring
      rw [hdet]
      exact Ideal.zero_mem _
    · by_cases hrr : r 0 = r 1
      · have hdet : (M.submatrix r c).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply, h00, h01, hM0, hM1]
          rw [hrr]
          ring
        rw [hdet]
        exact Ideal.zero_mem _
      · have hdet : (M.submatrix r c).det =
            x (r 0) * y (r 1) - x (r 1) * y (r 0) := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply, h00, h01, hM0, hM1]
          ring
        rw [hdet]
        exact Ideal.subset_span ⟨⟨(r 0, r 1), hrr⟩, rfl⟩
    · by_cases hrr : r 0 = r 1
      · have hdet : (M.submatrix r c).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply, h00, h01, hM0, hM1]
          rw [hrr]
          ring
        rw [hdet]
        exact Ideal.zero_mem _
      · have hdet : (M.submatrix r c).det =
            x (r 1) * y (r 0) - x (r 0) * y (r 1) := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply, h00, h01, hM0, hM1]
          ring
        rw [hdet]
        exact Ideal.subset_span ⟨⟨(r 1, r 0), Ne.symm hrr⟩, rfl⟩
    · have hdet : (M.submatrix r c).det = 0 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, h00, h01, hM1]
        ring
      rw [hdet]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    dsimp only
    refine Ideal.subset_span ⟨(![p.val.1, p.val.2], id), ?_⟩
    have hdet : (M.submatrix ![p.val.1, p.val.2] id).det =
        x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hM0, hM1]
      ring
    exact hdet

end HodgeAtoms
