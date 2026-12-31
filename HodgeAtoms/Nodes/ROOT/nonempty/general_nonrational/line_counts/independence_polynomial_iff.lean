module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The vanishing of the stacked determinant cuts out exactly the linearly dependent pairs.
Let `a + b = 4`, so the `(a+1)+(b+1) = 6` rows of a pair `(M, N)` are six vectors of `ℂ⁶`.
There is a polynomial `Δ` in the entries, nonzero, whose nonvanishing at `(M, N)` is
equivalent to linear independence of the combined rows.

Child of `incidence_kleiman_smooth_locus_open` (assessment #718, child (B)): the two-sided
independence polynomial. `HodgeAtoms.incidence_independence_polynomial` gives one direction
(nonvanishing implies independence); determinants over a field also give the converse, via
`Matrix.linearIndependent_row_iff_isUnit` and `Matrix.isUnit_iff_isUnit_det`. -/
@[blueprint "independence_polynomial_iff"]
theorem independence_polynomial_iff (a b : ℕ) (hab : a + b = 4) :
    ∃ Δ : MvPolynomial ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) ℂ, Δ ≠ 0 ∧
      ∀ (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ),
        LinearIndependent ℂ (Sum.elim M.row N.row) ↔
          MvPolynomial.eval (Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ N p.1 p.2)) Δ ≠ 0 := by
  -- cardinality and reindexing equivalence
  have hcard : Fintype.card (Fin (a + 1) ⊕ Fin (b + 1)) = 6 := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : (Fin (a + 1) ⊕ Fin (b + 1)) ≃ Fin 6 := Fintype.equivFinOfCardEq hcard
  let ι := ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6))
  -- map (row, col) to the corresponding variable index
  let φ : (Fin (a + 1) ⊕ Fin (b + 1)) × Fin 6 → ι :=
    fun q => Sum.elim (fun i => Sum.inl (i, q.2)) (fun i => Sum.inr (i, q.2)) q.1
  -- generic square matrix over MvPolynomial
  let G : Matrix (Fin 6) (Fin 6) (MvPolynomial ι ℂ) :=
    Matrix.of fun k j => MvPolynomial.X (φ (e.symm k, j))
  refine ⟨G.det, ?_, ?_⟩
  · -- Δ ≠ 0 via the basis witness
    intro hzero
    let M0 : Matrix (Fin (a + 1)) (Fin 6) ℂ :=
      Matrix.of fun i j => if e (Sum.inl i) = j then 1 else 0
    let N0 : Matrix (Fin (b + 1)) (Fin 6) ℂ :=
      Matrix.of fun i j => if e (Sum.inr i) = j then 1 else 0
    let ev0 : ι → ℂ := Sum.elim (fun p => M0 p.1 p.2) (fun p => N0 p.1 p.2)
    have heval : MvPolynomial.eval ev0 G.det = 1 := by
      have hmap := RingHom.map_det (MvPolynomial.eval ev0) G
      rw [hmap]
      -- the evaluated matrix is the identity
      have hMat : (MvPolynomial.eval ev0).mapMatrix G = 1 := by
        ext k j
        simp [G, φ, ev0, M0, N0]
        cases h : e.symm k with
        | inl i =>
          simp
          rw [← h]
          simp [e, Matrix.one_apply]
        | inr i =>
          simp
          rw [← h]
          simp [e, Matrix.one_apply]
      rw [hMat, Matrix.det_one]
    rw [hzero] at heval
    simp at heval
  · intro M N
    let ev : ι → ℂ := Sum.elim (fun p => M p.1 p.2) (fun p => N p.1 p.2)
    -- the evaluated matrix, reindexed along e
    let B : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.of fun k j => Sum.elim M N (e.symm k) j
    have heval : MvPolynomial.eval ev G.det = B.det := by
      have hmap := RingHom.map_det (MvPolynomial.eval ev) G
      rw [hmap]
      congr 1
      ext k j
      simp [G, φ, ev, B]
      cases h : e.symm k with
      | inl i => rfl
      | inr i => rfl
    have hrow : B.row = (Sum.elim M.row N.row) ∘ ⇑e.symm := by
      funext k j
      cases h : e.symm k with
      | inl i => rfl
      | inr i => rfl
    rw [heval]
    constructor
    · intro hLi
      -- independence of the rows makes `B` a unit, hence `det B ≠ 0`
      have hBindep : LinearIndependent ℂ B.row := by
        rw [hrow]
        exact (linearIndependent_equiv e.symm).mpr hLi
      have hunit : IsUnit B := (Matrix.linearIndependent_row_iff_isUnit).mp hBindep
      have hunitdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hunit
      exact isUnit_iff_ne_zero.mp hunitdet
    · intro hdet
      -- a nonzero determinant makes the rows independent
      have hBindep : LinearIndependent ℂ B.row := B.linearIndependent_rows_of_det_ne_zero hdet
      rw [hrow] at hBindep
      exact (linearIndependent_equiv e.symm).mp hBindep

end HodgeAtoms
