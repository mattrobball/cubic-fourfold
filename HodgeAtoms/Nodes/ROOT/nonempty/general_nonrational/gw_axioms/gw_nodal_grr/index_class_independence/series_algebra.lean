module

public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Ring.Invertible
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- An algebra identity for ratios of total Chern series: if `a₀ * a₁ = a * x`,
`b₀ * b₁ = b * y` and `x = v * y`, and the relevant elements commute pairwise, then
`a * b⁻¹ = (a₀ * b₀⁻¹) * (a₁ * b₁⁻¹) * v⁻¹` in a ring, where all denominators are units. -/
theorem ratio_inverse_eq_of_commute {R : Type*} [Ring R]
    {a b a₀ a₁ b₀ b₁ v x y : R}
    (h_yv : Commute y v) (h_vb : Commute v b)
    (h_b0b1 : Commute b₀ b₁) (h_b0a1 : Commute b₀ a₁)
    (hax : a₀ * a₁ = a * x) (hby : b₀ * b₁ = b * y) (hx : x = v * y)
    (hb : IsUnit b) (hb₀ : IsUnit b₀) (hb₁ : IsUnit b₁) (hv : IsUnit v) (hy : IsUnit y) :
    a * Ring.inverse b =
      (a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁) * Ring.inverse v := by
  let U : R := b * y * v
  have hU : IsUnit U := (hb.mul hy).mul hv
  have hL : a * Ring.inverse b * U = a₀ * a₁ := by
    dsimp only [U]
    calc (a * Ring.inverse b) * (b * y * v)
        = a * (Ring.inverse b * ((b * y) * v)) := by
          rw [mul_assoc a (Ring.inverse b) ((b * y) * v)]
      _ = a * (Ring.inverse b * (b * (y * v))) := by
          rw [mul_assoc b y v]
      _ = a * ((Ring.inverse b * b) * (y * v)) := by
          rw [← mul_assoc (Ring.inverse b) b (y * v)]
      _ = a * (y * v) := by rw [Ring.inverse_mul_cancel b hb, one_mul]
      _ = a * (v * y) := by rw [h_yv.eq]
      _ = a * x := by rw [← hx]
      _ = a₀ * a₁ := by rw [hax.symm]
  have hR : ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁) * Ring.inverse v) * U =
      a₀ * a₁ := by
    have h_iv_b : Commute (Ring.inverse v) b :=
      (h_vb.symm.ringInverse_right).symm
    have h_iv_y : Commute (Ring.inverse v) y :=
      (h_yv.ringInverse_right).symm
    have h_iv_B : Commute (Ring.inverse v) (b * y) :=
      h_iv_b.mul_right h_iv_y
    have h_b0_ib1 : Commute b₀ (Ring.inverse b₁) :=
      h_b0b1.ringInverse_right
    have hAB : ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) * (b * y) =
        a₀ * a₁ := by
      rw [← hby]
      calc ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) * (b₀ * b₁)
          = (((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) * b₀) * b₁ := by
            rw [← mul_assoc]
        _ = (((a₀ * Ring.inverse b₀) * ((a₁ * Ring.inverse b₁) * b₀)) * b₁) := by
            rw [mul_assoc ((a₀ * Ring.inverse b₀)) (a₁ * Ring.inverse b₁) b₀]
        _ = (((a₀ * Ring.inverse b₀) * (a₁ * (Ring.inverse b₁ * b₀))) * b₁) := by
            rw [mul_assoc a₁ (Ring.inverse b₁) b₀]
        _ = (((a₀ * Ring.inverse b₀) * (a₁ * (b₀ * Ring.inverse b₁))) * b₁) := by
            rw [h_b0_ib1.symm.eq]
        _ = (((a₀ * Ring.inverse b₀) * ((a₁ * b₀) * Ring.inverse b₁)) * b₁) := by
            rw [← mul_assoc a₁ b₀ (Ring.inverse b₁)]
        _ = (((a₀ * Ring.inverse b₀) * ((b₀ * a₁) * Ring.inverse b₁)) * b₁) := by
            rw [h_b0a1.symm.eq]
        _ = (((a₀ * Ring.inverse b₀) * (b₀ * (a₁ * Ring.inverse b₁))) * b₁) := by
            rw [mul_assoc b₀ a₁ (Ring.inverse b₁)]
        _ = ((((a₀ * Ring.inverse b₀) * b₀) * (a₁ * Ring.inverse b₁)) * b₁) := by
            rw [← mul_assoc ((a₀ * Ring.inverse b₀)) b₀ (a₁ * Ring.inverse b₁)]
        _ = (((a₀ * (Ring.inverse b₀ * b₀)) * (a₁ * Ring.inverse b₁)) * b₁) := by
            rw [mul_assoc a₀ (Ring.inverse b₀) b₀]
        _ = (((a₀ * 1) * (a₁ * Ring.inverse b₁)) * b₁) := by
            rw [Ring.inverse_mul_cancel b₀ hb₀]
        _ = ((a₀ * (a₁ * Ring.inverse b₁)) * b₁) := by
            rw [mul_one a₀]
        _ = (a₀ * ((a₁ * Ring.inverse b₁) * b₁)) := by
            rw [mul_assoc a₀ (a₁ * Ring.inverse b₁) b₁]
        _ = (a₀ * (a₁ * (Ring.inverse b₁ * b₁))) := by
            rw [mul_assoc a₁ (Ring.inverse b₁) b₁]
        _ = (a₀ * (a₁ * 1)) := by
            rw [Ring.inverse_mul_cancel b₁ hb₁]
        _ = a₀ * a₁ := by rw [mul_one a₁]
    dsimp only [U]
    calc (((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) * Ring.inverse v) *
          ((b * y) * v)
        = ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) *
            (Ring.inverse v * ((b * y) * v)) := by
          rw [mul_assoc (((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)))
            (Ring.inverse v) ((b * y) * v)]
      _ = ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) *
            ((Ring.inverse v * (b * y)) * v) := by
          rw [← mul_assoc (Ring.inverse v) (b * y) v]
      _ = ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) *
            (((b * y) * Ring.inverse v) * v) := by
          rw [h_iv_B.eq]
      _ = ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) *
            ((b * y) * (Ring.inverse v * v)) := by
          rw [mul_assoc (b * y) (Ring.inverse v) v]
      _ = (((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) * (b * y)) *
            (Ring.inverse v * v) := by
          rw [← mul_assoc ((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁))
            (b * y) (Ring.inverse v * v)]
      _ = (((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) * (b * y)) * 1 := by
          rw [Ring.inverse_mul_cancel v hv]
      _ = (((a₀ * Ring.inverse b₀) * (a₁ * Ring.inverse b₁)) * (b * y)) := by
          rw [mul_one]
      _ = a₀ * a₁ := hAB
  exact hU.mul_right_cancel (hL.trans hR.symm)

/-- Total Chern series of two constant-rank Cartesian finite locally free modules on a
separated finite-type Deligne–Mumford stack commute as elements of the power series ring. -/
theorem chernTotalSeries_commute
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F G : StackFiniteLocallyFreeModule Y.X) (r s : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (G.pullback x).rank t = s) :
    Commute (PowerSeries.mk (chernOperationTotal Y hY F r hF))
      (PowerSeries.mk (chernOperationTotal Y hY G s hG)) := by
  show PowerSeries.mk (chernOperationTotal Y hY F r hF) *
      PowerSeries.mk (chernOperationTotal Y hY G s hG) =
    PowerSeries.mk (chernOperationTotal Y hY G s hG) *
      PowerSeries.mk (chernOperationTotal Y hY F r hF)
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [← Finset.Nat.sum_antidiagonal_swap
    (f := fun p => chernOperationTotal Y hY G s hG p.1 *
      chernOperationTotal Y hY F r hF p.2)]
  apply Finset.sum_congr rfl
  intro p _
  exact (chernOperationTotal_commute Y hY F G r s hF hG p.1 p.2).eq

end HodgeAtoms.Stack
