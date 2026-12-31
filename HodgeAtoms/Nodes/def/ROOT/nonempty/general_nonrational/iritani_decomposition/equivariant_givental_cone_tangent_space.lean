module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«22ddb38cda5ec4e5b763d628_public».equivariantGiventalConeWithTangents
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_target_geometry_public.masterTarget_borelStage
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.List
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Sat.CNF.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Separation.Sigma

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped DirectSum MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The equivariant Givental cone of the master blowup, together with its tangent spaces. -/
@[blueprint
  "def.ROOT.nonempty.general_nonrational.iritani_decomposition.equivariant_givental_cone_tangent_space"]
def equivariantGiventalConeTangentSpace
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterTarget X I).left)
    {β : Type} [DecidableEq (masterEffectiveMonoid X I)]
    [Finset.HasAntidiagonal (masterEffectiveMonoid X I)]
    (numerical : β → masterEffectiveMonoid X I) (represented : ℕ → β → Prop)
    (classes : ℕ → masterEffectiveMonoid X I → Finset β)
    (support : ∀ n d c, c ∈ classes n d ↔ represented n c ∧ numerical c = d)
    (stages : letI := masterTorusAction X I gKir
      letI := masterTorusAction_continuousSMul X I gKir
      ∀ n d s, FiniteBorelDescendantStage (classes n d) n s (2 * s)
        (borelApproximation (ComplexPoint (masterTarget X I)) s)
        (borelApproximation PUnit s))
    (co : letI := masterTorusAction X I gKir
      letI := masterTorusAction_continuousSMul X I gKir
      DescendantCoordinates (BorelPiece (ComplexPoint (masterTarget X I))))
    (conditions :
      letI := masterTorusAction X I gKir
      letI := masterTorusAction_continuousSMul X I gKir
      ∀ (n : ℕ) (d : masterEffectiveMonoid X I)
        (insertions : Fin n → (⨁ j, BorelPiece (ComplexPoint (masterTarget X I)) j))
        (k : Fin n → ℕ),
        ∃ bound,
        (fun {Bounded Compatible : Prop} (_ : Bounded → Compatible → _) => Bounded ∧ Compatible)
          (tequivariantGromovWittenDescendantTheory d (classes n d) numerical (represented n)
            (support n d) (ComplexPoint (masterTarget X I)) (stages n d) insertions k bound)) :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    ConeWithTangents co
      (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I (masterBlowup_left X.over I ▸ ω)) laurentLevel := by
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  let stageGeometry := masterTarget_borelStage X I r hr hcodim gKir
  let m := stageGeometry.choose
  let hs := stageGeometry.choose_spec.choose
  let hY := stageGeometry.choose_spec.choose_spec
  letI := hs
  exact equivariantGiventalConeWithTangents
    (ComplexPoint (masterTarget X I)) m hY
    (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I (masterBlowup_left X.over I ▸ ω))
    numerical represented classes support stages co conditions

end HodgeAtoms
