module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Preadditive

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

section

variable (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (ω : AmpleRealDivisorClass Y.scheme) {L : ℕ}
  (degree : Fin (L + 1) → ℕ)

/-- The ample energy on the effective numerical curve classes of `Y`. -/
abbrev ampleNovikovEnergy : ↥(effectiveNumericalCurveClasses Y.structureMap) →+ ℝ :=
  (ampleCurveEnergy Y.structureMap ω).comp (effectiveNumericalCurveClasses Y.structureMap).subtype




end

section






end

section








end

end HodgeAtoms
