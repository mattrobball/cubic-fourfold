module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_target_geometry
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
import HodgeConjecture.Definitions.Topology.Dimension.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_poincare_pairing_public.loopLaurentPoincarePairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_target_geometry_public.masterTarget_borelStage
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_public.laurentNovikovMonomial
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Sat.CNF.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.Topology.Separation.Sigma

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

open EquivariantLoop
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (gKir : degenerationGeometry X.over I
    ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass (DeformationCenter[X.over,I]).blowUp)
  (d : {a : ℕ // 0 < a} → ℕ)

/-- The complex dimension of the master target `W`. -/
def masterTargetDimension : ℕ :=
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  TopologicalSpace.dim (masterTarget X I).left

/-- The equivariant cohomology `H_W = H_T^*(W; ℂ)` of the master target. -/
abbrev MasterCohomology : Type :=
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  BorelCohomologyRing (ComplexPoint (masterTarget X I)) ℂ

/-- The source `T`-equivariant Poincaré pairing `⟨α, β⟩_{W,T} = p_*^T(α ∪ β)` on
`H_W = H_T^*(W; ℂ)`, with values in `H_T^*(pt; ℂ)`. -/
def masterSourcePairing :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    BorelCohomologyRing (ComplexPoint (masterTarget X I)) ℂ →ₗ[ℂ]
      BorelCohomologyRing (ComplexPoint (masterTarget X I)) ℂ →ₗ[ℂ]
        BorelCohomologyRing PUnit.{1} ℂ :=
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  letI : SmoothOfRelativeDimension (masterTargetDimension X I)
      (masterTarget X I).hom := SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
  have hStage : BorelStageComplexManifolds (ComplexPoint (masterTarget X I))
      (masterTargetDimension X I) := by
    obtain ⟨m, hs, hStage⟩ := masterTarget_borelStage X I r hr hcodim gKir
    have hm : m = masterTargetDimension X I :=
      (@SmoothOfRelativeDimension.dim_eq _ (masterTarget X I).hom _ _ m hs).symm
    subst hm
    exact hStage
  borelPoincarePairing (masterTargetDimension X I) hStage


/-- The source pairing extended over the completed coefficients and then coefficientwise and
continuously over the graded Novikov completion `Hcal_W`, linearly in `z`. -/
@[blueprint "master_loop_poincare_pairing"]
def masterLoopPoincarePairing :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) →ₗ[ℂ]
      gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) →ₗ[ℂ]
        gradedLaurentNovikovCompletion PUnit.{1} d
          (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) :=
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  letI : SmoothOfRelativeDimension (masterTargetDimension X I)
      (masterTarget X I).hom := SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
  have hStage : BorelStageComplexManifolds (ComplexPoint (masterTarget X I))
      (masterTargetDimension X I) := by
    obtain ⟨m, hs, hStage⟩ := masterTarget_borelStage X I r hr hcodim gKir
    have hm : m = masterTargetDimension X I :=
      (@SmoothOfRelativeDimension.dim_eq _ (masterTarget X I).hom _ _ m hs).symm
    subst hm
    exact hStage
  loopLaurentPoincarePairing (masterTargetDimension X I) hStage d
    (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω)
    (masterCurveEnergy_nonneg X I ω)

/-- The total-degree-`w` part of `Hcal_W`. -/
def masterLoopPiece (w : ℤ) :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    Submodule ℂ (gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
      (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω)) :=
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  NativeFilteredGradedModuleCompletion.piece
    (laurentNovikovDegreePiece (ComplexPoint (masterTarget X I)) d
      (masterCurveDegree X I r hr hcodim gKir))
    (laurentNovikovEnergyFiltration (ComplexPoint (masterTarget X I)) d
      (masterCurveEnergy X I ω))
    (laurentNovikovEnergyFiltration_antitone _ d (masterCurveEnergy X I ω)) w

/-- The element `α Q^β z^k` of `Hcal_W`, linearly in `α ∈ H_W`. -/
def masterLoopMonomial (β : masterEffectiveMonoid X I) (k : ℤ) :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    BorelCohomologyRing (ComplexPoint (masterTarget X I)) ℂ →ₗ[ℂ]
      gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) :=
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  (laurentNovikovMonomial (ComplexPoint (masterTarget X I)) d
    (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) β k).comp
    (borelBulkConstant (ComplexPoint (masterTarget X I)) d)

/-- The element `c Q^β z^k` of the scalar loop module, linearly in `c ∈ H_T^*(pt; ℂ)`. -/
def masterScalarMonomial (β : masterEffectiveMonoid X I) (k : ℤ) :
    BorelCohomologyRing PUnit.{1} ℂ →ₗ[ℂ]
      gradedLaurentNovikovCompletion PUnit.{1} d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) :=
  (laurentNovikovMonomial PUnit.{1} d (masterCurveDegree X I r hr hcodim gKir)
    (masterCurveEnergy X I ω) β k).comp (borelBulkConstant PUnit.{1} d)

end HodgeAtoms
