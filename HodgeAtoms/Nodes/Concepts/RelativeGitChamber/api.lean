module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber
import all HodgeAtoms.Nodes.Concepts.RelativeGitChamber

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The degree-zero pullback tensor-power comparison is the oplax monoidal unit
comparison of pullback. -/
theorem pullbackTensorPowComparison_zero {X Z : Scheme} (f : Z ⟶ X) (L : X.Modules) :
    pullbackTensorPowComparison f L 0 =
      Functor.OplaxMonoidal.η (Scheme.Modules.pullback f) := by
  rfl

/-- The successor pullback tensor-power comparison is the oplax monoidal tensor
comparison followed by the comparison in the second factor. -/
theorem pullbackTensorPowComparison_succ {X Z : Scheme} (f : Z ⟶ X) (L : X.Modules) (d : ℕ) :
    pullbackTensorPowComparison f L (d + 1) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L (TauCeti.tensorPow L d) ≫
        ((Scheme.Modules.pullback f).obj L ◁ pullbackTensorPowComparison f L d) := by
  rfl

end HodgeAtoms
