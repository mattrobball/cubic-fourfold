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

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The comparison of pullback of a tensor power with the tensor power of the pullback. -/
def pullbackTensorPowComparison {X Z : Scheme} (f : Z ⟶ X) (L : X.Modules) :
    (d : ℕ) → (Scheme.Modules.pullback f).obj (TauCeti.tensorPow L d) ⟶
      TauCeti.tensorPow ((Scheme.Modules.pullback f).obj L) d
  | 0 => Functor.OplaxMonoidal.η (Scheme.Modules.pullback f)
  | d + 1 => Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L (TauCeti.tensorPow L d) ≫
      ((Scheme.Modules.pullback f).obj L ◁ pullbackTensorPowComparison f L d)


section InvariantSections




end InvariantSections




end HodgeAtoms
