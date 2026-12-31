module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Int.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

universe u

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

@[expose] public noncomputable section


/-- Ordinary numerical classes are the kernel of the cocharacter projection. -/
def masterOrdinaryInclusion {N1 : Type u} (d : N1) (x y : ℤ) : MasterCurveCoordinate N1 :=
  MasterCurveCoordinate.mk d x y 0

theorem masterOrdinary_numericalProjection {N1 : Type u} (d : N1) (x y : ℤ) :
    (masterOrdinaryInclusion d x y).curveDegree = d :=
  rfl

theorem masterOrdinary_cocharacter {N1 : Type u} (d : N1) (x y : ℤ) :
    masterCocharacter (masterOrdinaryInclusion d x y) = 0 :=
  rfl

theorem masterCocharacter_eq_zero_iff {N1 : Type u} (β : MasterCurveCoordinate N1) :
    masterCocharacter β = 0 ↔ ∃ d x y, β = masterOrdinaryInclusion d x y := by
  constructor
  · intro h
    refine ⟨β.curveDegree, β.infinityDegree, β.exceptionalDegree, ?_⟩
    obtain ⟨d, x, y, m⟩ := β
    simp [masterCocharacter, masterOrdinaryInclusion] at h ⊢
    simp [h]
  · rintro ⟨d, x, y, rfl⟩
    rfl

end

public noncomputable section


end

end HodgeAtoms
