module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

@[expose] public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped AlgebraicGeometry

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The two effective fibre generators suffice for all three relative exponents. -/
theorem giventalShift_relativeOffsets_of_fibres {A : Type*} [AddCommGroup A]
    (E : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hfibre : (0, ![1, -1, 0]) ∈ E) (hline : (0, ![0, 1, 0]) ∈ E) (b : ℤ) :
    (0, ![b - min b 0, 0, 0]) ∈ E ∧
      (0, ![-min b 0, b, 0]) ∈ E ∧ (0, ![-min b 0, 0, 0]) ∈ E := by
  let fibre : A × (Fin 3 → ℤ) := (0, ![1, -1, 0])
  let line : A × (Fin 3 → ℤ) := (0, ![0, 1, 0])
  have hsum : fibre + line ∈ E := E.add_mem hfibre hline
  have hz : (0, ![0, 0, 0]) ∈ E := by
    convert E.zero_mem using 1
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  have hmul (n : ℤ) (hn : 0 ≤ n) {v : A × (Fin 3 → ℤ)} (hv : v ∈ E) :
      n • v ∈ E := by
    simpa only [← natCast_zsmul, Int.toNat_of_nonneg hn] using E.nsmul_mem hv n.toNat
  by_cases hb : 0 ≤ b
  · rw [min_eq_right hb]
    refine ⟨?_, ?_, by simpa only [neg_zero] using hz⟩
    · convert hmul b hb hsum using 1
      apply Prod.ext
      · simp [fibre, line]
      · funext i
        fin_cases i <;> simp [fibre, line]
    · convert hmul b hb hline using 1
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> simp
  · rw [min_eq_left (le_of_not_ge hb)]
    have hneg : 0 ≤ -b := by omega
    refine ⟨by simpa only [sub_self] using hz, ?_, ?_⟩
    · convert hmul (-b) hneg hfibre using 1
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> simp
    · convert hmul (-b) hneg hsum using 1
      apply Prod.ext
      · simp [fibre, line]
      · funext i
        fin_cases i <;> simp [fibre, line]


end HodgeAtoms
