module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Group.Fin.Tuple
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace HodgeAtoms.BlowupCoefficientRings

@[blueprint "blowup_x_cone_substitution_cutoff"]
theorem cxConeSubstitutionCutoff
    {A : Type} [AddCommGroup A]
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW_coord2 : ∀ q ∈ QW, q.2 2 = 0)
    (he1 : (0, ![1, -1, 0]) ∈ QW)
    (eQW : QW →+ ℝ)
    (heQW_nonneg : ∀ q : QW, 0 ≤ eQW q)
    (he1_pos : 0 < eQW ⟨(0, ![1, -1, 0]), he1⟩)
    (hfin_QW : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
    (φX : (A × (Fin 3 → ℤ)) →+ ℝ)
    (s : ℕ) (hs_pos : 0 < (s : ℤ))
    (N M : ℕ) :
    let π := (blowupSubstitutionCoordinates A s).1
    let ν := (blowupSubstitutionCoordinates A s).2
    ∃ K : ℕ, ∀ (c : A × (Fin 3 → ℤ)),
      c ∈ QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])} →
      ∀ (hcπ : π c ∈ QW),
      eQW ⟨π c, hcπ⟩ < ((N + 1 : ℕ) : ℝ) →
      ν c < (M : ℤ) →
      φX c < ((K + 1 : ℕ) : ℝ) := by
  -- Bound the two cone exponents: a is bounded by the Q-weight of π c,
  -- and then b is bounded by the Laurent exponent ν c.
  set A0 := Nat.ceil ((((N + 1 : ℕ) : ℝ)) / eQW ⟨(0, ![1, -1, 0]), he1⟩) with hA0
  set B0 := M + s * A0 with hB0
  set TT := {q : QW | eQW q < ((N + 1 : ℕ) : ℝ)} with hTT
  set F := (fun p : QW × (ℕ × ℕ) => p.1.1 + p.2.1 • (0, ![1, 0, -1]) + p.2.2 • (0, ![0, -1, 1])) ''
      (TT ×ˢ (Set.Iic A0 ×ˢ Set.Iic B0)) with hF
  have hFfin : F.Finite := by
    have hTTfin : TT.Finite := by
      rw [hTT]
      exact hfin_QW _
    rw [hF]
    exact ((hTTfin.prod ((Set.finite_Iic A0).prod (Set.finite_Iic B0)))).image _
  obtain ⟨Bnd, hBnd⟩ : ∃ B : ℝ, ∀ c ∈ F, φX c ≤ B := by
    refine Set.Finite.induction_on F hFfin ?_ ?_
    · refine ⟨0, fun c hc => ?_⟩
      simp at hc
    · intro x sF _ _ ih
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (φX x), fun y hy => ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact le_max_right _ _
      · exact le_trans (hB y hy) (le_max_left _ _)
  refine ⟨Nat.ceil Bnd, fun c hc hcπ hπc hνc => ?_⟩
  rw [AddSubmonoid.mem_sup] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  rw [AddSubmonoid.mem_sup] at hy
  obtain ⟨qL, hq, w, hw, rfl⟩ := hy
  rw [AddSubmonoid.mem_closure_singleton] at hw hz
  obtain ⟨a, rfl⟩ := hw
  obtain ⟨b, rfl⟩ := hz
  have hπv : (blowupSubstitutionCoordinates A s).1 (0, ![0, -1, 1]) = 0 := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  have hπu : (blowupSubstitutionCoordinates A s).1 (0, ![1, 0, -1]) = (0, ![1, -1, 0]) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  have hπq : (blowupSubstitutionCoordinates A s).1 qL = qL := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      · show qL.2 0 = qL.2 0
        rfl
      · show qL.2 1 + qL.2 2 = qL.2 1
        rw [hQW_coord2 qL hq, add_zero]
      · show (0 : ℤ) = qL.2 2
        exact (hQW_coord2 qL hq).symm
  have hπc_eq : (blowupSubstitutionCoordinates A s).1 (qL + a • (0, ![1, 0, -1]) + b • (0, ![0, -1, 1])) =
      qL + a • (0, ![1, -1, 0]) := by
    rw [map_add, map_add, map_nsmul, map_nsmul, hπq, hπu, hπv]
    simp
  have hπcQW : (⟨(blowupSubstitutionCoordinates A s).1 (qL + a • (0, ![1, 0, -1]) + b • (0, ![0, -1, 1])), hcπ⟩ : QW) =
      ⟨qL, hq⟩ + a • ⟨(0, ![1, -1, 0]), he1⟩ := by
    apply Subtype.ext
    exact hπc_eq
  have hπe : eQW ⟨(blowupSubstitutionCoordinates A s).1 (qL + a • (0, ![1, 0, -1]) + b • (0, ![0, -1, 1])), hcπ⟩ =
      eQW ⟨qL, hq⟩ + (a : ℝ) * eQW ⟨(0, ![1, -1, 0]), he1⟩ := by
    rw [hπcQW, map_add, map_nsmul, nsmul_eq_mul]
  rw [hπe] at hπc
  have hnn : (0 : ℝ) ≤ (a : ℝ) * eQW ⟨(0, ![1, -1, 0]), he1⟩ :=
    mul_nonneg (Nat.cast_nonneg a) he1_pos.le
  have ha_lt : (a : ℝ) < ((N + 1 : ℕ) : ℝ) / eQW ⟨(0, ![1, -1, 0]), he1⟩ :=
    (lt_div_iff₀ he1_pos).mpr (lt_of_le_of_lt (le_add_of_nonneg_left (heQW_nonneg ⟨qL, hq⟩)) hπc)
  have haA : a ≤ A0 := by
    have h := le_trans ha_lt.le (Nat.le_ceil ((((N + 1 : ℕ) : ℝ)) / eQW ⟨(0, ![1, -1, 0]), he1⟩))
    rw [hA0]
    exact_mod_cast h
  have hqTT : eQW ⟨qL, hq⟩ < ((N + 1 : ℕ) : ℝ) := by linarith [hπc, hnn]
  have hνc_eq : (blowupSubstitutionCoordinates A s).2 (qL + a • (0, ![1, 0, -1]) + b • (0, ![0, -1, 1])) =
      (s : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    set γ := ({ toFun := fun x => x.2 2
                map_zero' := rfl
                map_add' := fun x y => rfl } : (A × (Fin 3 → ℤ)) →+ ℤ) with hγdef
    have hγ : ∀ x : A × (Fin 3 → ℤ), γ x = x.2 2 := fun x => rfl
    have hγu : γ (0, ![1, 0, -1]) = -1 := rfl
    have hγv : γ (0, ![0, -1, 1]) = 1 := rfl
    have hcoord : (qL + a • (0, ![1, 0, -1]) + b • (0, ![0, -1, 1])).2 2 = (b : ℤ) - (a : ℤ) := by
      rw [← hγ, map_add, map_add, map_nsmul, map_nsmul, hγ qL, hQW_coord2 qL hq, hγu, hγv,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    show (s : ℤ) * (qL + a • (0, ![1, 0, -1]) + b • (0, ![0, -1, 1])).2 2 = (s : ℤ) * ((b : ℤ) - (a : ℤ))
    rw [hcoord]
  rw [hνc_eq] at hνc
  have hsa : (s : ℤ) * (a : ℤ) ≤ (s : ℤ) * (A0 : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast haA) hs_pos.le
  have hsb : (s : ℤ) * (b : ℤ) < (M : ℤ) + (s : ℤ) * (A0 : ℤ) := by
    have h : (s : ℤ) * (b : ℤ) - (s : ℤ) * (a : ℤ) < (M : ℤ) := by
      have he : (s : ℤ) * ((b : ℤ) - (a : ℤ)) = (s : ℤ) * (b : ℤ) - (s : ℤ) * (a : ℤ) := by ring
      rw [← he]
      exact hνc
    linarith [h, hsa]
  have hb_le : (b : ℤ) ≤ (s : ℤ) * (b : ℤ) := by
    calc (b : ℤ) = 1 * (b : ℤ) := by ring
      _ ≤ (s : ℤ) * (b : ℤ) := mul_le_mul_of_nonneg_right hs_pos (Int.natCast_nonneg b)
  have hbB : b ≤ B0 := by
    have h : (b : ℤ) ≤ (M : ℤ) + (s : ℤ) * (A0 : ℤ) := (lt_of_le_of_lt hb_le hsb).le
    rw [hB0]
    exact_mod_cast h
  have hcF : (qL + a • (0, ![1, 0, -1]) + b • (0, ![0, -1, 1])) ∈ F := by
    rw [hF]
    have hmem : (⟨qL, hq⟩, a, b) ∈ TT ×ˢ (Set.Iic A0 ×ˢ Set.Iic B0) :=
      ⟨hqTT, Set.mem_Iic.mpr haA, Set.mem_Iic.mpr hbB⟩
    exact Set.mem_image_of_mem _ hmem
  have hφ := hBnd _ hcF
  push_cast
  linarith [hφ, Nat.le_ceil Bnd]

end HodgeAtoms.BlowupCoefficientRings
