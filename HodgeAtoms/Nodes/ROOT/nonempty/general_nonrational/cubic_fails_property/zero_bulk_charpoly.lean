module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.NormDet

/-!
Characteristic polynomial of the zero-bulk matrix `3M`.

`Matrix.charpoly N` is `det (X * I - N)`.
-/

public section

open Polynomial

/-- Characteristic polynomial of three times the 5×5 zero-bulk matrix.

For a commutative ring `R` and `α β : R`, the matrix has rows
`(0, 0, α, 0, 0)`, `(1, 0, 0, β, 0)`, `(0, 1, 0, 0, α)`, `(0, 0, 1, 0, 0)`,
`(0, 0, 0, 1, 0)`. The second conjunct is `R = ℂ⟦q⟧` with `α = a * q` and
`β = b * q`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.zero_bulk_charpoly"]
theorem zero_bulk_charpoly :
    (∀ {R : Type} [CommRing R] (α β : R),
      let M : Matrix (Fin 5) (Fin 5) R :=
        !![0, 0, α, 0, 0;
           1, 0, 0, β, 0;
           0, 1, 0, 0, α;
           0, 0, 1, 0, 0;
           0, 0, 0, 1, 0]
      (3 • M).charpoly = X ^ 5 - C (27 * (2 * α + β)) * X ^ 2 ∧
        (3 • M).charpoly = X ^ 2 * (X ^ 3 - C (27 * (2 * α + β)))) ∧
    (∀ a b : ℂ,
      let q : PowerSeries ℂ := PowerSeries.X
      let M : Matrix (Fin 5) (Fin 5) (PowerSeries ℂ) :=
        !![0, 0, PowerSeries.C a * q, 0, 0;
           1, 0, 0, PowerSeries.C b * q, 0;
           0, 1, 0, 0, PowerSeries.C a * q;
           0, 0, 1, 0, 0;
           0, 0, 0, 1, 0]
      (3 • M).charpoly =
        X ^ 2 * (X ^ 3 - C (27 * (PowerSeries.C (2 * a + b) * q)))) := by
  have general {R : Type} [CommRing R] (α β : R) :
      (3 • (!![0, 0, α, 0, 0;
               1, 0, 0, β, 0;
               0, 1, 0, 0, α;
               0, 0, 1, 0, 0;
               0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) R)).charpoly =
        X ^ 5 - C (27 * (2 * α + β)) * X ^ 2 ∧
      (3 • (!![0, 0, α, 0, 0;
               1, 0, 0, β, 0;
               0, 1, 0, 0, α;
               0, 0, 1, 0, 0;
               0, 0, 0, 1, 0] : Matrix (Fin 5) (Fin 5) R)).charpoly =
        X ^ 2 * (X ^ 3 - C (27 * (2 * α + β))) := by
    let M : Matrix (Fin 5) (Fin 5) R :=
      !![0, 0, α, 0, 0;
         1, 0, 0, β, 0;
         0, 1, 0, 0, α;
         0, 0, 1, 0, 0;
         0, 0, 0, 1, 0]
    have hA :
        Matrix.charmatrix (3 • M) =
          !![X, 0, -C (3 * α), 0, 0;
             -3, X, 0, -C (3 * β), 0;
             0, -3, X, 0, -C (3 * α);
             0, 0, -3, X, 0;
             0, 0, 0, -3, X] := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [M, map_ofNat, map_mul]
    have hdet :
        (3 • M).charpoly = X ^ 5 - C (27 * (2 * α + β)) * X ^ 2 := by
      rw [Matrix.charpoly, hA]
      eval_det
      simp only [map_mul, map_add, map_ofNat]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    ring
  refine And.intro ?_ ?_
  · intro R _ α β M
    exact general α β
  · intro a b q M
    have hfac := (general (PowerSeries.C a * q) (PowerSeries.C b * q)).2
    rw [hfac]
    refine congrArg (fun c : PowerSeries ℂ => X ^ 2 * (X ^ 3 - C c)) ?_
    have hlin :
        2 * (PowerSeries.C a * q) + PowerSeries.C b * q =
          (2 * PowerSeries.C a + PowerSeries.C b) * q := by
      ring
    rw [show 27 * (2 * (PowerSeries.C a * q) + PowerSeries.C b * q) =
        27 * ((2 * PowerSeries.C a + PowerSeries.C b) * q) from
      congrArg (fun t => 27 * t) hlin]
    refine congrArg (fun t => 27 * (t * q)) ?_
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_add]
