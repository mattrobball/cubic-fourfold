module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

@[expose] public noncomputable section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped AlgebraicGeometry BigOperators MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Finite Chern multiplier of one normal weight. For `q < 0` this is the product of the unit
factors over `q < c ≤ 0`; for `q = 0` it is `1`; for `q > 0` it is the inverse of the product
over `0 < c ≤ q`. -/
def iritaniChernMultiplier {R : Type u} [CommMonoid R] (factor : ℤ → Rˣ) (q : ℤ) : Rˣ :=
  if q < 0 then ∏ c ∈ Finset.Ioc q 0, factor c
  else if q = 0 then 1
  else (∏ c ∈ Finset.Ioc 0 q, factor c)⁻¹





end HodgeAtoms
