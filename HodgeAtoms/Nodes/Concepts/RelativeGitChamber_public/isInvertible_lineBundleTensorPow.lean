module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.graded_algebra_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms


/-- Tensor powers of a line bundle are invertible. -/
theorem isInvertible_lineBundleTensorPow {X : Scheme}
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (d : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (TauCeti.tensorPow L.obj d) := by
  induction d with
  | zero => exact TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit X
  | succ d ih =>
    let K : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨TauCeti.tensorPow L.obj d, ih⟩
    exact (L ⊗ K).property

section InvariantSections




end InvariantSections




end HodgeAtoms
