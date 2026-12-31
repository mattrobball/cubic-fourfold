module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import Mathlib.Analysis.Complex.Basic

/-!
# The standard frames of an associated line bundle over a finite Borel stage
-/

public section

open Bundle Set

namespace HodgeAtoms

local notation "E[" s "]" => Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)

/-- The coordinate `e_i` as a unit, with value `1` where it vanishes. -/
noncomputable def stageUnit {s : ℕ} (i : Fin (s + 1)) (e : E[s]) : ℂˣ :=
  if h : e.val i ≠ 0 then Units.mk0 (e.val i) h else 1

/-- The coordinate unit where the coordinate does not vanish. -/
theorem coe_stageUnit {s : ℕ} (i : Fin (s + 1)) (e : E[s]) (he : e.val i ≠ 0) :
    (stageUnit i e : ℂ) = e.val i := by
  simp [stageUnit, he]

/-- The coordinate unit depends only on the value of the coordinate. -/
theorem stageUnit_congr {s t : ℕ} (i : Fin (s + 1)) (j : Fin (t + 1)) (e : E[s]) (e' : E[t])
    (h : e.val i = e'.val j) : stageUnit i e = stageUnit j e' := by
  simp only [stageUnit, h]

/-- The coordinate unit is equivariant. -/
theorem stageUnit_smul {s : ℕ} (i : Fin (s + 1)) (t : ℂˣ) (e : E[s])
    (he : e.val i ≠ 0) : stageUnit i (t • e) = t * stageUnit i e := by
  have hte : (t : ℂ) * e.val i ≠ 0 := mul_ne_zero (Units.ne_zero t) he
  ext
  simp [stageUnit, he, hte, Units.smul_def]

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
  (s : ℕ)

omit [TopologicalSpace Y] [ContinuousSMul ℂˣ Y] in
/-- The normalized second coordinate of a point of the stage does not depend on the
representative. -/
theorem stageUnit_inv_smul_eq (i : Fin (s + 1)) (e e' : E[s]) (y y' : Y)
    (h : (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y s) =
      (TauCeti.BalancedProduct.mk ℂˣ e' y' : borelApproximation Y s)) (he : e'.val i ≠ 0) :
    (stageUnit i e)⁻¹ • y = (stageUnit i e')⁻¹ • y' := by
  obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  obtain rfl : t • e' = e := congrArg Prod.fst ht
  obtain rfl : t • y' = y := congrArg Prod.snd ht
  rw [stageUnit_smul i t e' he, mul_inv_rev, mul_smul, inv_smul_smul]

/-- The domain of a standard frame. -/
theorem mem_stage_baseSet (a : Fin (s + 1) × Y) (e : E[s]) (y : Y) :
    (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y s) ∈
        (borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).baseSet a ↔
      e.val a.1 ≠ 0 ∧ (stageUnit a.1 e)⁻¹ • y ∈ (trivializationAt ℂ L a.2).baseSet :=
  Iff.rfl

/-- The transition functions of the standard frames. -/
theorem stage_coordChange (a b : Fin (s + 1) × Y) (e : E[s]) (y : Y) (v : ℂ)
    (ha : e.val a.1 ≠ 0) (hb : e.val b.1 ≠ 0) :
    (borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).coordChange a b
        (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation Y s) v =
      (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
          ((stageUnit a.1 e * (stageUnit b.1 e)⁻¹) • (stageUnit a.1 e)⁻¹ • y)
        (ρ (stageUnit a.1 e * (stageUnit b.1 e)⁻¹) ((stageUnit a.1 e)⁻¹ • y)
          ((trivializationAt ℂ L a.2).symmL ℂ ((stageUnit a.1 e)⁻¹ • y) v)) := by
  change (if e.val a.1 ≠ 0 ∧ e.val b.1 ≠ 0 then
      (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
          ((stageUnit a.1 e * (stageUnit b.1 e)⁻¹) • (stageUnit a.1 e)⁻¹ • y)
        ∘L ρ (stageUnit a.1 e * (stageUnit b.1 e)⁻¹) ((stageUnit a.1 e)⁻¹ • y)
        ∘L (trivializationAt ℂ L a.2).symmL ℂ ((stageUnit a.1 e)⁻¹ • y)
    else 0) v = _
  rw [ite_eq_left ⟨ha, hb⟩]
  rfl

end HodgeAtoms
