module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The fiber product of two schemes locally of finite presentation over `B`
is locally of finite presentation over `B`. -/
@[blueprint "hilbert_graph_ambient_locally_finite_presentation"]
theorem ambientLocallyOfFinitePresentation {B : Scheme.{u}} (P : Over B)
    [LocallyOfFinitePresentation P.hom] (Y : Over B)
    [LocallyOfFinitePresentation Y.hom] :
    LocallyOfFinitePresentation (pullback.fst P.hom Y.hom ≫ P.hom) :=
  inferInstance

end HodgeAtoms.HilbertGraph
