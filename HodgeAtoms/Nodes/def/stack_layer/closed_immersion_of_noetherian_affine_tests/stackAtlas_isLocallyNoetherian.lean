module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A smooth atlas of a stack over a locally Noetherian base, locally of finite type over it,
is locally Noetherian. -/
@[blueprint "stackAtlas_isLocallyNoetherian"]
theorem stackAtlas_isLocallyNoetherian
    {S : Scheme.{u}} [IsLocallyNoetherian S] {Y : Stack.StackOver S}
    (A : Stack.SmoothAtlas Y.X.toSchPseudofunctor)
    (hLFT : LocallyOfFiniteType (Y.atlasStr A)) :
    IsLocallyNoetherian A.U := by
  haveI := hLFT
  exact LocallyOfFiniteType.isLocallyNoetherian (Y.atlasStr A)

end HodgeAtoms
