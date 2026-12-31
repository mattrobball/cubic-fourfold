module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_symmetric
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_nondegenerate
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_monomial
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.Topology.Order.LowerUpperTopology

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

open EquivariantLoop
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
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

/-- The `T`-equivariant Poincaré pairing of the master target `W`: the source pairing
`⟨α, β⟩_{W,T} = p_*^T(α ∪ β)` on `H_W = H_T^*(W; ℂ)` with values in `H_T^*(pt; ℂ)`, extended over
the completed coefficients `R_W = H_T^*(pt; ℂ)[[b]]` with the Koszul rule and then coefficientwise
and continuously over the graded Novikov completion `Hcal_W`. The extended pairing is
graded-symmetric and nondegenerate, and on each Novikov coefficient it is the source pairing. -/
@[blueprint "change.24dcf1cedeb63c28a74236e3"]
def masterEquivariantPoincarePairing :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    { p : (
          BorelCohomologyRing (ComplexPoint (masterTarget X I)) ℂ →ₗ[ℂ]
            BorelCohomologyRing (ComplexPoint (masterTarget X I)) ℂ →ₗ[ℂ]
              BorelCohomologyRing PUnit.{1} ℂ) ×
        (gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
              (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) →ₗ[ℂ]
            gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
              (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) →ₗ[ℂ]
              gradedLaurentNovikovCompletion PUnit.{1} d
                (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω)) //
      p = (masterSourcePairing X I r hr hcodim gKir,
        masterLoopPoincarePairing X I r hr hcodim gKir ω d) ∧
      (∀ (u v : ℤ)
          (x y : gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
            (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω)),
        x ∈ masterLoopPiece X I r hr hcodim gKir ω d u →
        y ∈ masterLoopPiece X I r hr hcodim gKir ω d v →
        p.2 x y = (u * v).negOnePow • p.2 y x) ∧
      p.2.Nondegenerate ∧
      ∀ (β β' : masterEffectiveMonoid X I) (k l : ℤ) (α α' : MasterCohomology X I gKir),
        p.2 (masterLoopMonomial X I r hr hcodim gKir ω d β k α)
            (masterLoopMonomial X I r hr hcodim gKir ω d β' l α') =
          masterScalarMonomial X I r hr hcodim gKir ω d (β + β') (k + l) (p.1 α α') } :=
  ⟨(masterSourcePairing X I r hr hcodim gKir,
      masterLoopPoincarePairing X I r hr hcodim gKir ω d), rfl,
    masterLoopPoincarePairing_symmetric X I r hr hcodim gKir ω d,
    masterLoopPoincarePairing_nondegenerate X I r hr hcodim gKir ω d,
    masterLoopPoincarePairing_monomial X I r hr hcodim gKir ω d⟩

end HodgeAtoms
