module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

/-- Descendant coordinates on `E[z]` for a graded space `E = ⨁ V_j`: a sequence, indexed by the
positive integers, of insertions `φ_a z^(k_a)` with `φ_a` homogeneous, which form a basis of
`E[z]`. -/
@[blueprint "descendant_coordinates"]
structure DescendantCoordinates where
  /-- The degree of the class `φ_a`. -/
  deg : {a : ℕ // 0 < a} → ℕ
  /-- The power `k_a` of `z` in the insertion. -/
  power : {a : ℕ // 0 < a} → ℕ
  /-- The class `φ_a`. -/
  cls : ∀ a, V (deg a)
  /-- The insertions form a basis of `E[z]`. -/
  basis : Module.Basis {a : ℕ // 0 < a} ℂ (ℕ →₀ ⨁ j, V j)
  basis_apply : ∀ a, basis a = Finsupp.single (power a) (DirectSum.lof ℂ ℕ V (deg a) (cls a))














end HodgeAtoms.FormalLoop
