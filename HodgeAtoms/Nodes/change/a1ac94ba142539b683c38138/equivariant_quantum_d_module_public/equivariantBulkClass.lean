module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}







/-- The classes `φ_i λ^k`, enumerated by the positive integers. -/
def equivariantBulkClass (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {L : ℕ}
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Idx) :
    BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
  borelLambda (ComplexPoint Y.over) ℂ ^ (equivariantBulkIndex L a).2 *
    φ (equivariantBulkIndex L a).1


section





end

end HodgeAtoms
