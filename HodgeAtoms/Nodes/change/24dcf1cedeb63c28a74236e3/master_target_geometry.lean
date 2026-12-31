module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.master_blowup_curves
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Comma.Final
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Galois.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.Computability.Primrec.List
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Range
import Mathlib.Data.Nat.Upto
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Order.Grade
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Closeds
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.CategoryTheory.Sites.Preadditive

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms.EquivariantLoop

open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)

/-- The energy of an effective curve class of `W` is nonnegative. -/
theorem masterCurveEnergy_nonneg
    (ω : AmpleRealDivisorClass (DeformationCenter[X.over,I]).blowUp)
    (β : masterEffectiveMonoid X I) : 0 ≤ masterCurveEnergy X I ω β := by
  letI : IsProper ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    letI := masterTarget_isProper X I
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  by_cases h : β = 0
  · rw [h, map_zero]
  · exact ((BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
      ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) ω).1 β h).le


end HodgeAtoms.EquivariantLoop
