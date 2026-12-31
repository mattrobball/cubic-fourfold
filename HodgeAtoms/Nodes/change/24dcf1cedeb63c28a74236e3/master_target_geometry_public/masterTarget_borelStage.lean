module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.master_blowup_curves
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.scheme_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.action_holomorphic
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.SuccPred.TypeTags
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Comma.Final
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.Computability.Primrec.List
import Mathlib.Data.FinEnum
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Sigma.Interval
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Grade
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StarOrdered
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Topology.Separation.Sigma

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms.EquivariantLoop

open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)


/-- The master target is smooth of some relative dimension, and the finite Borel approximations
of its complex points are compact complex manifolds with holomorphic homogeneous-coordinate
trivializations. -/
@[blueprint "master_target_borel_stage"]
theorem masterTarget_borelStage
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ∃ (m : ℕ) (hs : SmoothOfRelativeDimension m (masterTarget X I).hom),
      letI := hs
      letI := masterTorusAction X I gKir
      letI := masterTorusAction_continuousSMul X I gKir
      BorelStageComplexManifolds (ComplexPoint (masterTarget X I)) m := by
  letI : ModObj (Grp.X Ttor) (masterTarget X I) := gKir.action
  letI : MulAction ℂˣ (ComplexPoint (masterTarget X I)) := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  obtain ⟨n, -, hw, -, hpW⟩ := degenerationExceptionalAndBlowupProjectiveSmooth X.over
    ⟨X.isIntegral, X.projective⟩ I r hr hcodim
  letI : SmoothOfRelativeDimension (n + 1) (masterTarget X I).hom := hw
  letI : IsProjective (masterTarget X I).hom := hpW
  exact ⟨n + 1, hw, finiteBorelAtlasOfHolomorphicAction (ComplexPoint (masterTarget X I)) (n + 1)
    (rankOneTorusComplexPointActionHolomorphic (masterTarget X I) (n + 1))⟩

end HodgeAtoms.EquivariantLoop
