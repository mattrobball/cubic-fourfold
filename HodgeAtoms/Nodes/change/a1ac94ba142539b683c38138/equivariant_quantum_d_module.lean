module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.CategoryTheory.Discrete.Basic

public noncomputable section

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

/-- The bulk coordinates `θ^{i,k}`, dual to the classes `φ_i λ^k`, enumerated by the positive
integers: the `a`-th coordinate has `i` and `k` the remainder and the quotient of `a - 1` modulo
the number `L + 1` of basis classes. -/
def equivariantBulkIndex (L : ℕ) (a : Idx) : Fin (L + 1) × ℕ :=
  (Fin.ofNat (L + 1) (a.1 - 1), (a.1 - 1) / (L + 1))








section





end

end HodgeAtoms
