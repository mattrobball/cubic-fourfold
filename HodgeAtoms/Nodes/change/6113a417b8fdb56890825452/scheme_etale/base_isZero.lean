module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FormallyUnramified

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- A formally unramified morphism of schemes has zero relative differential
sheaf (the vanishing needed to turn the triangle exact sequence into an
isomorphism). -/
@[blueprint "stack_relative_differential_scheme_etale_base_isZero"]
theorem schemeDifferentialPair_isZero_of_formallyUnramified {W' W : Scheme.{u}}
    (j : W' ⟶ W) [FormallyUnramified j] :
    Limits.IsZero (schemeDifferentialPair j).1 := by
  let e : (schemeDifferentialPair j).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials j :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap j)).symm
  exact Limits.IsZero.of_iso
    (Stacks.AlgebraicGeometry.Scheme.Hom.isZero_relativeDifferentials_of_formallyUnramified j) e

end HodgeAtoms
