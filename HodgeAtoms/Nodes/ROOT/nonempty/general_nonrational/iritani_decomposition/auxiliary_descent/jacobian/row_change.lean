module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic

public section

open scoped Classical
open Finset Matrix

namespace HodgeAtoms

/-- A constant change of rows over `ℂ` of a unit matrix: if `N l (i β)` agrees with the
`P l a`-multiples of the unit `M a β` along an equivalence `i : K ≃ L` of the column index
with the target index, then the map `w ↦ (l ↦ ∑ α, N l α * w α)` from `L → S` to `I → S` is
bijective. The map factors as precomposition with `i`, then `M *ᵥ`, then `P.map (algebraMap ℂ S) *ᵥ`,
each of which is bijective. -/
theorem bijective_of_row_column_change {I K L S : Type} [Fintype I] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq K] [CommRing S] [Algebra ℂ S]
    (P : Matrix I K ℂ) (P' : Matrix K I ℂ) (h1 : P * P' = 1) (h2 : P' * P = 1)
    (M : Matrix K K S) (hM : IsUnit M) (i : K ≃ L) (N : I → L → S)
    (hN : ∀ l β, N l (i β) = ∑ a, P l a • M a β) :
    Function.Bijective fun (w : L → S) l => ∑ α, N l α * w α := by
  classical
  -- Precomposition with the equivalence `i` is bijective.
  have hpre : Function.Bijective fun w : L → S => w ∘ i := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ h
      funext l
      have h' := congrFun h (i.symm l)
      simpa [Function.comp_apply, Equiv.apply_symm_apply] using h'
    · intro v
      refine ⟨v ∘ i.symm, ?_⟩
      funext β
      simp [Function.comp_apply, Equiv.symm_apply_apply]
  -- Left multiplication by the unit `M` is bijective.
  have hunit : (↑hM.unit : Matrix K K S) * (↑(hM.unit⁻¹) : Matrix K K S) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hunit' : (↑(hM.unit⁻¹) : Matrix K K S) * (↑hM.unit : Matrix K K S) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hM.unit_spec] at hunit
  rw [hM.unit_spec] at hunit'
  have hmul1 : M * (↑(hM.unit⁻¹) : Matrix K K S) = 1 := hunit
  have hmul1' : (↑(hM.unit⁻¹) : Matrix K K S) * M = 1 := hunit'
  have hMinv : Function.LeftInverse
      (fun v => (↑(hM.unit⁻¹) : Matrix K K S) *ᵥ v) (fun v => M *ᵥ v) := by
    intro v
    show (↑(hM.unit⁻¹) : Matrix K K S) *ᵥ (M *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hmul1', Matrix.one_mulVec]
  have hMinv' : Function.RightInverse
      (fun v => (↑(hM.unit⁻¹) : Matrix K K S) *ᵥ v) (fun v => M *ᵥ v) := by
    intro v
    show M *ᵥ ((↑(hM.unit⁻¹) : Matrix K K S) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]
  have hMmul : Function.Bijective fun w' : K → S => M *ᵥ w' :=
    ⟨hMinv.injective, hMinv'.surjective⟩
  -- Left multiplication by `P.map (algebraMap ℂ S)` is bijective.
  let Pbar : Matrix I K S := P.map (algebraMap ℂ S)
  let P'bar : Matrix K I S := P'.map (algebraMap ℂ S)
  have hPP : Pbar * P'bar = 1 := by
    have h := congrArg (Matrix.map · (algebraMap ℂ S)) h1
    rw [Matrix.map_mul, Matrix.map_one (algebraMap ℂ S) (map_zero _) (map_one _)] at h
    exact h
  have hP'P : P'bar * Pbar = 1 := by
    have h := congrArg (Matrix.map · (algebraMap ℂ S)) h2
    rw [Matrix.map_mul, Matrix.map_one (algebraMap ℂ S) (map_zero _) (map_one _)] at h
    exact h
  have hPinv : Function.LeftInverse
      (fun v => P'bar *ᵥ v) (fun v => Pbar *ᵥ v) := by
    intro v
    show P'bar *ᵥ (Pbar *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hP'P, Matrix.one_mulVec]
  have hPinv' : Function.RightInverse
      (fun v => P'bar *ᵥ v) (fun v => Pbar *ᵥ v) := by
    intro v
    show Pbar *ᵥ (P'bar *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  have hPmul : Function.Bijective fun v : K → S => Pbar *ᵥ v :=
    ⟨hPinv.injective, hPinv'.surjective⟩
  -- The map factors as precomposition, `M *ᵥ`, then `Pbar *ᵥ`.
  have hcomp : (fun (w : L → S) l => ∑ α, N l α * w α) =
      fun w => Pbar *ᵥ (M *ᵥ (w ∘ i)) := by
    funext w l
    have hstep : ∑ α : L, N l α * w α = ∑ β : K, N l (i β) * w (i β) :=
      (Equiv.sum_comp i (fun α => N l α * w α)).symm
    rw [hstep]
    calc ∑ β : K, N l (i β) * w (i β)
        = ∑ β, ∑ a, (P l a • M a β) * w (i β) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hN l β, Finset.sum_mul]
      _ = ∑ a, ∑ β, (P l a • M a β) * w (i β) := Finset.sum_comm
      _ = ∑ a, algebraMap ℂ S (P l a) * ∑ β, M a β * w (i β) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Algebra.smul_def, mul_assoc]
      _ = (Pbar *ᵥ M *ᵥ (w ∘ i)) l := by
          rw [Matrix.mulVec_apply_eq_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mulVec_apply_eq_sum]
          rfl
  rw [hcomp]
  exact hPmul.comp (hMmul.comp hpre)

end HodgeAtoms

