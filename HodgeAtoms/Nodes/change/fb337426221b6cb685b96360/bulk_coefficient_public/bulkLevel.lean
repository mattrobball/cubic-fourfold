module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.BulkIndex
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop



variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (d : {a : ℕ // 0 < a} → ℕ)

/-- A filtration step from which on the coefficient of `b^μ` vanishes: one more than the sum of
`a + μ_a` over the even coordinates in `b^μ` and of `a` over the odd ones. -/
def bulkLevel {d : {a : ℕ // 0 < a} → ℕ} (μ : BulkIndex d) : ℕ :=
  (μ.1.support.sum fun a => a.1.1 + μ.1 a) + (μ.2.sum fun a => a.1.1) + 1








end HodgeAtoms.FormalLoop
