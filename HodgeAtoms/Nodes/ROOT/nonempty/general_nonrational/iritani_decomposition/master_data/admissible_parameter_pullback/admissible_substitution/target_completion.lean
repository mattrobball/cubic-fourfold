module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false


/-- The Laurent graded completion `R[z]((a))`, `a = 𝔮^{-1/𝔰}`, used by `blowupCoefficientRings`:
`deg z = 2`, and `deg a = -2` for even `r`, `deg a = -1` for odd `r`. -/
noncomputable def blowupLaurent (R : Type) [CommRing R] (r : ℤ) :
    LaurentGradedCompletionData R 2 (if Even r then -2 else -1) :=
  laurentGradedCompletion R 2 (by omega) _ (by split_ifs <;> omega)

/-- The commutative ring structure of the Laurent graded completion `blowupLaurent R r`. -/
noncomputable instance blowupLaurentCommRing (R : Type) [CommRing R] (r : ℤ) :
    CommRing (blowupLaurent R r).1 :=
  (blowupLaurent R r).2.1

/-- The `R`-algebra structure of the Laurent graded completion `blowupLaurent R r`. -/
noncomputable instance blowupLaurentAlgebra (R : Type) [CommRing R] (r : ℤ) :
    Algebra R (blowupLaurent R r).1 :=
  (blowupLaurent R r).2.2.1











end HodgeAtoms.BlowupCoefficientRings
